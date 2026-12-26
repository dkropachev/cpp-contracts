"""Prepare selected typed interfaces from retained Program and Object checks.

This module runs no checker, compiler or executable. It consumes actual scoped
kernel transcripts and their complete retained input inventories. The newly
emitted interface/ABI equalities remain obligations until separately checked.
A conditional report is never an Object-origin, closed-link or binary theorem.
"""

import json
from pathlib import Path
import re

from .boundaries import (
    RATTLE_X86_64_LINUX_ABI,
    abi_profile_from_selected,
    normalize_boundary_status_map,
)
from .capture import CompositionError, _implementation
from .evidence import MODEL_ROOTS, SOURCE_ROOTS, _inventory_current, _kernel_invocation, _kernel_run, _parse_kernel_log
from .layout import Layout, require_declarations
from .rto import Reader, Refusal, reify_object
from .selected import SelectedAbi, _file, _read, _snapshot

CORE_SHA256 = "6db1113308bc074a14faa4c76b09117190e138f28c86223f8a1f6a72a5c7c891"
IMAGE = "sha256:7702c5d1fda92a5c02e6f19d70c5f1f631a4b0a5e52f6f3b3fbdd5c6d4d0b04d"
PROGRAM_ROOTS = ("Own17Program.verified",) + tuple(
    "Own17Program." + role + suffix
    for role in ("arithmetic", "bridge", "leaf", "main") for suffix in ("_quoted", "_plain", ""))
OBJECT_ROOTS = tuple("Rattle-artifact_rto-specs." + role + "." + suffix
                     for role in ("Calls", "Bridge", "Leaf")
                     for suffix in ("full_file_split", "payload_split", "listing_stripped",
                                    "object_decodes", "limits_decodes", "header_decodes")) + (
    "Rattle-artifact_rto-specs.Edges.calls_imports_bridge",
    "Rattle-artifact_rto-specs.Edges.bridge_imports_leaf")
FUNCTIONS = {"main": ("Main", "Calls", "calls::main"),
             "bridge": ("Bridge", "Bridge", "bridge::forward"),
             "leaf": ("Leaf", "Leaf", "leaf::verified"),
             "arithmetic": ("Arithmetic", None, "core::num::unsigned::arithmetic::impl-u32::wrapping_add")}
SCOPE = "actual checked source Program/Object/ABI components with UNCHECKED typed interface bridge; no closed link or executable claim"
GAPS = {
    "typed-interface-and-ABI": "new header/ABI goals require actual checks; generated source is not proof",
    "source-to-native": "Origin/HasCrate/HasCompiled/IsCode/IsPiece remain issue16 conditions; source bodies are not assumed callees",
    "closed-native-link": "CanLink/IsLinked require all ordered objects, Start, imports, placements and relocation targets",
    "runtime-and-load": "actual runtime, allocator/overflow/TLS/stack, WithRuntime/WhenLoaded remain explicit conditions",
    "executable-preservation": "no IsCompiledFrom/Compiles/IsBuiltFrom witness; full MIR-envelope equality remains separate",
}


def _require(condition, message):
    if not condition:
        raise CompositionError(message)


def _expect_file(item):
    actual = _file(item["file"])
    _require(actual["sha256"] == item["sha256"] and actual["size"] == item["bytes"],
             "retained proof input changed: " + item["file"])
    return actual


def _parse_exact_log(text, argv, roots, inputs, exit_code):
    _require(_kernel_invocation(argv, roots, "nat,char,string"), "unexpected interface kernel invocation")
    tail = argv[max(i for i, word in enumerate(argv) if word == "--show") + 2:]
    _require(tail[:len(inputs)] == inputs and len(inputs) == len(set(inputs)), "kernel input order differs")
    lines = text.splitlines()
    phases = []
    for name in ("new", "proved"):
        positions = [i for i, line in enumerate(lines) if line == "kernel: " + name]
        _require(len(positions) == 1, "missing or duplicate kernel phase")
        phases.append(positions[0])
    _require(phases[0] < phases[1], "kernel phases reversed")
    summaries = {}
    for n, phase in enumerate(("new", "proved")):
        end = phases[n + 1] if n == 0 else next(
            (i for i in range(phases[n] + 1, len(lines)) if lines[i].startswith("checked: ")), len(lines))
        rows = []
        for line in lines[phases[n] + 1:end]:
            match = re.match(r'^"([^"\n]+)": .*modules? checked(?:[^;]*)?;', line)
            if match:
                _require("limited" not in line.lower() and ", but for the proofs named below" not in line,
                         "limited kernel input")
                rows.append(match[1])
        _require(rows == inputs, "both complete ordered kernel input summaries required")
        summaries[phase] = rows
    parsed = _parse_kernel_log(text.rstrip(), roots, exit_code=exit_code, cache_count=len(inputs))
    parsed["ordered_cache_inputs"] = summaries
    return parsed


def _packet(plan_path, run, roots, expected_inputs):
    """Bind retained execution, every input view and actual printed terms."""
    plan_path, run = Path(plan_path), Path(run)
    plan, state, boot = _read(plan_path), _read(run / "status.json"), _read(run / "bootstrap.json")
    _require(_file(plan_path)["sha256"] == boot["plan_sha256"], "proof plan changed")
    _require(plan["requested_roots"] == list(roots), "another proof root set")
    _require(state["tools"]["core_sha256"] == CORE_SHA256 and plan["resources"]["image"] == IMAGE,
             "proof uses another checker or image")
    _require(state["whole_exit"] == state["kernel"]["exit_code"] and not state["protection_failure"]
             and not state["post_checks_errors"], "proof input protection failed")
    kernel = state["kernel"]
    _require(not kernel["timed_out"] and not kernel["resident_limited"] and kernel["stop_reason"] is None,
             "proof stopped before completion")
    _require(kernel["command"] == plan["kernel"]["command"] and kernel["cwd"] == plan["kernel"]["cwd"],
             "actual kernel invocation differs from frozen plan")
    prefix = ["/usr/local/bin/antt-core", "--kernel", "both", "-j", "2", "--process-memory"]
    prefix += (["10GiB", "--step-limit", "200000000"] if roots == PROGRAM_ROOTS else ["3GiB"])
    prefix += ["--allow-native-ext", "nat,char,string"]
    _require(kernel["command"][:len(prefix)] == prefix and kernel["command"][len(prefix)] == "--show",
             "unreviewed kernel flags/configuration")
    inputs = list(plan["kernel"]["inputs_existing_exact_producer_order"])
    if "required_fresh_own_cache" in plan["kernel"]:
        inputs.append(plan["kernel"]["required_fresh_own_cache"])
    _require(len(inputs) == expected_inputs, "wrong complete producer closure")
    log = _file(kernel["log"])
    _require(log["sha256"] == kernel["log_sha256"], "kernel transcript changed")
    parsed = _parse_exact_log(Path(log["path"]).read_text(), kernel["command"], roots, inputs, kernel["exit_code"])
    references = {name: _expect_file(item) for name, item in plan["references"].items()}
    manifests = {}
    inventory = {}
    # These inventories retain all views, including duplicate canonical items.
    for prefix in ("cache", "decoder20-cache", "native33-cache", "generated-cache"):
        before, after = run / (prefix + "-before.json"), run / (prefix + "-after.json")
        if not before.exists():
            continue
        _require(after.exists() and _read(before) == _read(after), "proof cache changed during check")
        current = _inventory_current(after)
        for directory, rows in current.items():
            _require(directory not in inventory or inventory[directory] == rows, "conflicting cache inventories")
            inventory[directory] = rows
        manifests[prefix] = {"before": _file(before), "after": _file(after),
                             "directories": len(current), "files": sum(map(len, current.values()))}
    # The decoder's fresh own cache uses the explicit generated-cache-after-kernel name.
    fresh = plan["kernel"].get("required_fresh_own_cache")
    if fresh and fresh not in inventory:
        after = run / "generated-cache-after-kernel.json"
        current = _inventory_current(after)
        _require(fresh in current, "missing fresh decoder cache")
        before = run / "generated-cache-before-kernel.json"
        _require(_read(before) == current, "fresh decoder cache changed during kernel check")
        inventory.update(current)
        manifests["generated-cache-after-kernel"] = {"before": _file(before), "after": _file(after)}
    _require(set(inputs) <= set(inventory), "invoked cache has no complete current inventory")
    extra = kernel["command"][max(i for i, word in enumerate(kernel["command"]) if word == "--show") + 2 + len(inputs):]
    if roots == PROGRAM_ROOTS:
        _require(extra == [plan["candidate_corefile"]["file"]], "missing exact closed Program core text")
        _expect_file(plan["candidate_corefile"])
        _require(_read(run / "candidate-corefile-before.json") == _read(run / "candidate-corefile-after.json")
                 == {key: plan["candidate_corefile"][key] for key in ("sha256", "bytes")},
                 "closed Program source changed")
    else:
        _require(not extra, "unaccounted decoder kernel inputs")
        _require(state["elaboration"]["exit_code"] == 0, "decoder elaboration did not pass")
    created, terminal = _read(run / "container-created.json"), _read(run / "container-terminal.json")
    _require(terminal["exit_code"] == 0, "terminal runtime inspection missing")
    terminal_rows = json.loads(terminal["stdout"])
    _require(isinstance(terminal_rows, list) and len(terminal_rows) == 1, "unexpected terminal runtime inspection")
    terminal = terminal_rows[0]
    _require(created["Id"] == terminal["Id"] and created["Image"] == terminal["Image"] == IMAGE
             and terminal["State"]["Pid"] == 0 and not terminal["State"].get("Running", False)
             and terminal["State"]["ExitCode"] == state["whole_exit"] and not terminal["State"]["OOMKilled"],
             "retained runtime did not finish this check")
    for name in ("source-views", "protected", "warm", "aspects", "metadata", "additional-protected"):
        before, after = run / (name + "-before.json"), run / (name + "-after.json")
        _require(_read(before) == _read(after), "protected input changed during proof: " + name)
        manifests[name] = {"before": _file(before), "after": _file(after)}
    return {"plan": _file(plan_path), "execution_record": _file(run / "status.json"), "bootstrap": _file(run / "bootstrap.json"),
            "kernel_log": log, "references": references, "inventories": manifests,
            "runtime_created": _file(run / "container-created.json"), "runtime_terminal": _file(run / "container-terminal.json"),
            "actual_scoped_terms": parsed, "all_cache_views_current": True,
            "publication_trust": "retained original execution and tool/cache capture; no new checker invocation"}, plan


def object_boundary_matrix(objects, known_internal_ids=()):
    """Account for every decoded definition/import/block and target, without trust promotion."""
    definitions, imports, targets, by_symbol = [], [], [], {}
    unresolved_declarations = {}
    layout = Layout()
    for ordinal, (role, model) in enumerate(objects.items()):
        for index, definition in enumerate(model["object"]["definitions"]):
            key = tuple(definition["declaration"]["symbol"])
            _require(key not in by_symbol, "duplicate actual object definition symbol")
            layout.add(key, bytes(definition["declaration"]["name"]), definition["contents"])
            row = {"object": role, "object_index": ordinal, "definition_index": index, **definition}
            definitions.append(row)
            by_symbol[key] = row
    layout.validate()
    for ordinal, (role, model) in enumerate(objects.items()):
        object_definitions = [d for d in definitions if d["object"] == role]
        declared = {tuple(d["declaration"]["symbol"]) for d in object_definitions}
        seen_imports = set()
        for index, declaration in enumerate(model["object"]["imports"]):
            key = tuple(declaration["symbol"])
            _require(key not in seen_imports, "duplicate import symbol in object: " + role)
            seen_imports.add(key)
            declared.add(key)
            provider = by_symbol.get(key)
            if provider:
                _require(provider["declaration"] == declaration, "known internal import has a different complete declaration")
            else:
                prior = unresolved_declarations.setdefault(key, declaration)
                _require(prior == declaration, "conflicting declarations for unresolved import")
            internal = declaration["symbol"][0] == "Function" and declaration["symbol"][1] in known_internal_ids
            imports.append({"object": role, "object_index": ordinal, "import_index": index,
                            "declaration": declaration, "provider": None if provider is None else
                            {key: provider[key] for key in ("object", "object_index", "definition_index")},
                            "treatment": "complete declaration matched; machine semantics conditional" if provider else
                            "missing internal native body; not trusted" if internal else "unresolved interface; not trusted"})
        object_targets = []
        for definition in object_definitions:
            contents = definition["contents"]
            for kind in ("relocations", "pointers"):
                for target in contents.get(kind, []):
                    target_key = tuple(target["target"])
                    object_targets.append(target_key)
                    targets.append({"object": role, "definition_index": definition["definition_index"],
                                    "kind": kind, **target, "definition_present": target_key in by_symbol,
                                    "treatment": "upstream placement/allowed-target/reach check pending"})
        require_declarations(role, object_targets, declared)
    return {"ordered_objects": list(objects), "definitions": definitions, "imports": imports, "targets": targets,
            "blocks": [{"object": role, "index": i, **block} for role, model in objects.items()
                       for i, block in enumerate(model["blocks"])],
            "counts": {"definitions": len(definitions), "imports": len(imports),
                       "blocks": sum(len(m["blocks"]) for m in objects.values()),
                       "unresolved_imports": sum(row["provider"] is None for row in imports)},
            "runtime_start_defined": ("Runtime", "Start") in by_symbol,
            "boundary_cases": {"allocation": "conditional; retain all allocator wrappers, heap data and overflow targets",
                               "system-calls": "conditional; pinned Linux runtime/environment/progress premises",
                               "unwinding": "ordinary C++ unwinding unsupported", "user-assembly": "unsupported",
                               "foreign-code": "ordinary foreign ABI/objects unsupported",
                               "loader": "conditional; no full WhenLoaded/IsLinked witness"},
            "link_witness": None, "source_to_native_witness": None}


class _MirSpan(Reader):
    def ty(self):
        tag = self.word(1)
        plain = ("Unit", "Bool", "Usize", "Isize", "RawPointer", "NonNull")
        if tag < len(plain):
            return "Ty." + plain[tag]
        if tag == 6:
            kind = self.word(1)
            if kind in (0, 2):
                return "Ty.Int IntTy." + ("U8" if kind == 0 else "U32")
        raise Refusal("selected interface has an unsupported type")

    def raw(self):
        count = self.compact()
        return (count - 1, self.packed()) if count else (0, b"")

    def items(self, method):
        count, data = self.raw()
        _require(count <= len(data), "MIR list count exceeds selected span")
        part = _MirSpan(data)
        result = [getattr(part, method)() for _ in range(count)]
        part.done()
        return result

    def term(self):
        _require(self.word(1) == 0, "selected interface requires primitive Type terms")
        return "Term.«Type» (" + self.ty() + ")"


def _function_spans(path, mir, program_terms):
    """Recheck small entire records; full-file decoding is not asserted."""
    records = _read(path)
    _require(set(records) == {v[0] for v in FUNCTIONS.values()}, "all four full functions are required")
    terms = {term["name"]: term["statement"] for term in program_terms}
    actual = {}
    for role, (module, _, name) in FUNCTIONS.items():
        c = records[module]
        _require(c["name"] == name and c["sha256"] == mir["sha256"] and c["file_bytes"] == mir["size"],
                 "selected function is for another MIR")
        _require(type(c["id"]) is int and 0 <= c["id"] < 2**64 and type(c["named_offset"]) is int
                 and c["named_offset"] >= 12 and len(c["named_bytes"]) <= 65536, "invalid bounded function span")
        with Path(mir["resolved_path"]).open("rb") as stream:
            envelope = stream.read(12)
            stream.seek(c["named_offset"])
            selected = stream.read(len(c["named_bytes"]))
        _require(int.from_bytes(envelope[:4], "little") == c["max_type_depth"] == 128
                 and int.from_bytes(envelope[4:], "little") == c["envelope_main"]
                 and selected == bytes(c["named_bytes"]), "actual selected MIR span changed")
        named = _MirSpan(selected)
        identifier, name_bytes = named.word(8), bytes(named.text())
        item_offset = named.at
        payload = named.packed()
        named.done()
        _require(identifier == c["id"] and name_bytes.decode("utf8") == name
                 and list(selected[item_offset:]) == c["item_bytes"]
                 and c["item_offset"] == c["named_offset"] + item_offset, "entire named function differs")
        function = _MirSpan(payload)
        parameters = function.compact()
        _require(parameters == 0, "generic interface parameters unsupported")
        generic_terms, arguments, result = function.items("term"), function.items("ty"), function.ty()
        signature_end = function.at
        variables = function.items("ty")
        _require(function.word(1) == 0, "selected interface requires Start entry")
        body_count, body = function.raw()
        function.done()
        header = payload[:signature_end] + b"\0\0\0"
        expected = {"generic_parameter_count": parameters, "terms": generic_terms, "arguments": arguments,
                    "result": result, "variables": variables, "body_count": body_count, "body_bytes": list(body),
                    "interface_bytes": list(len(header).to_bytes(4, "little") + header)}
        _require(all(c[key] == value for key, value in expected.items()), "candidate header/body projection differs from full record")
        statement = terms["Own17Program." + role]
        _require(f'.functions (\\nat {identifier}))' in statement
                 and f'"Rattle-artifact_calls-specs.{module}.selected.@abbrev" {{0}}' in statement,
                 "actual Program membership is for another complete function")
        actual[role] = {**expected, "id": identifier, "name": name, "module": module,
                        "named_offset": c["named_offset"], "named_bytes": c["named_bytes"],
                        "item_bytes": c["item_bytes"], "envelope_main": c["envelope_main"],
                        "max_type_depth": c["max_type_depth"], "Program_statement": statement}
    return actual


def _header_goals(objects, functions):
    """Typed goals over the existing independently checked complete operands."""
    text = ("-- UNCHECKED typed interface bridge; no Origin/CanLink or machine semantics witness.\n"
            "from RattleGenerated.Prelude use ThisTarget\n"
            "mod Interfaces {𝓁} ⦃this_target : ThisTarget⦄ where\n"
            "from Rattle.mir.specs.Items use function_of\n"
            "from Rattle.mir.types use item-Entry as Entry\n"
            "from Rattle.x64_refinement.specs.Convention use in_word\n"
            "from Rattle.x64_refinement.specs.Internal.Frame use Shapes, signature_for\n"
            "from std.List use [], ◌∷◌\n"
            "from std.Path use refl, ◌≡◌\n")
    roots, bindings = [], {}
    for role, (module, rto_module, name) in FUNCTIONS.items():
        if role == "arithmetic":
            continue
        object_role = "calls" if role == "main" else role
        model, c = objects[object_role], functions[role]
        found = [(i, d) for i, d in enumerate(model["object"]["definitions"])
                 if d["declaration"]["symbol"] == ["Function", c["id"]]]
        _require(len(found) == 1, "selected actual native definition missing or ambiguous")
        index, definition = found[0]
        _require(bytes(definition["declaration"]["name"]).decode("utf8") == name
                 and definition["contents"]["kind"] == "Code", "actual native declaration name/kind differs")
        expected_arguments = [] if role == "main" else ["Ty.Int IntTy.U32"]
        _require(c["arguments"] == expected_arguments and c["result"] == "Ty.Int IntTy." + ("U8" if role == "main" else "U32")
                 and not c["terms"], "no selected scalar ABI rule for this complete header")
        text += (f"from Rattle.artifact_calls.specs.{module} {{𝓁}} use selected as {role}_selected\n"
                 f"from Rattle.artifact_rto.specs.{rto_module} {{𝓁}} use header as {role}_header\n")
        bindings[role] = {"object": object_role, "definition_index": index,
                          "declaration": definition["declaration"], "function_id": c["id"],
                          "canonical_payload": c["interface_bytes"],
                          "native_interface_bytes": definition["declaration"]["interface"],
                          "decoder_root": f"Rattle-artifact_rto-specs.{rto_module}.header_decodes",
                          "Program_root": "Own17Program." + role}
    text += "from Rattle.artifact_rto.specs.Edges {𝓁} use calls_imports_bridge, bridge_imports_leaf\n\n"
    for role in bindings:
        text += (f"pub {role}_header_matches : {role}_header ≡ record {role}_selected {{\n"
                 "  variables = []; entry = Entry.Start; body = record { count = 0; bytes = [] };\n"
                 f"}}\n{role}_header_matches = refl\n\n")
        params = "[]" if role == "main" else "[ in_word ]"
        text += (f"pub {role}_signature : (shapes : Shapes) →\n"
                 f"  signature_for shapes (function_of {role}_selected).parameters (function_of {role}_selected).result\n"
                 f"    ≡ record {{ parameters = {params}; result = in_word }}\n"
                 f"{role}_signature _ = refl\n\n")
        roots.extend(["Rattle-artifact_interfaces-specs.Interfaces." + role + suffix
                      for suffix in ("_header_matches", "_signature")])
    # Reexport both exact declaration equalities with explicit operands/types.
    # A declaration match is not a CanLink inhabitant.
    edges = []
    for source_role, target_role, theorem, name in (("calls", "bridge", "calls_imports_bridge", "main_import"),
                                                  ("bridge", "leaf", "bridge_imports_leaf", "bridge_import")):
        target = bindings[target_role]
        definition = target["declaration"]
        indices = [i for i, d in enumerate(objects[source_role]["object"]["imports"]) if d == definition]
        _require(len(indices) == 1, "actual internal imported declaration missing or ambiguous")
        source_module = "Calls" if source_role == "calls" else "Bridge"
        target_module = "Bridge" if target_role == "bridge" else "Leaf"
        text = text.replace("from Rattle.artifact_rto.specs.Edges",
                            f"from Rattle.artifact_rto.specs.{source_module} {{𝓁}} use import_{indices[0]} as {name}_declaration\n"
                            f"from Rattle.artifact_rto.specs.{target_module} {{𝓁}} use definition_{target['definition_index']} as {name}_definition\n"
                            "from Rattle.artifact_rto.specs.Edges", 1)
        text += (f"pub {name} : {name}_declaration ≡ {name}_definition.declaration\n"
                 f"{name} = {theorem}\n\n")
        roots.append("Rattle-artifact_interfaces-specs.Interfaces." + name)
        edges.append({"caller_object": source_role, "import_index": indices[0],
                      "callee_object": target_role, "definition_index": target["definition_index"],
                      "complete_declaration": definition, "existing_equality_root": "Rattle-artifact_rto-specs.Edges." + theorem})
    return {"Lib.antt": "pub mod Interfaces\n", "Interfaces.antt": text}, roots, bindings, edges


def _historical_source(receipt_path, selected):
    """Read the original version-bound component; never call it current under a new producer."""
    import base64
    receipt = _read(receipt_path)
    item = receipt["report"]
    report_file = _file(item["file"])
    _require(report_file["sha256"] == item["sha256"], "historical source report changed")
    report = _read(item["file"])
    _require(receipt["implementation_head"] == "8fb3426a1475b5f719d7b8f14d351d09d8269b63",
             "unsupported historical source producer")
    _require(report["source_binding"] == selected["source_binding"]
             and report["configuration"]["operand_namespace"] == "Rattle.leaf.specs",
             "historical source relation uses another complete context")
    _require(receipt["source_request"] == report["source_request"] and receipt["source_options"] == report["source_options"],
             "historical source request/options differ")
    config, binding = report["configuration"], selected["source_binding"]
    source_function = next(f for profile in report["source_assessment"]["profiles"]
                           if profile["id"] == binding["profile_id"]
                           for f in profile["functions"] if f["target_id"] == binding["target_id"])
    expected_contexts = [relation["context"] for relation in source_function["relations"]]
    original = _read(config["original_ir"])
    original_function = next(f for profile in original["profiles"] if profile["id"] == binding["profile_id"]
                             for f in profile["functions"] if f["id"] == binding["target_id"])
    actual_contexts = []
    literal = {}
    for path, expected in report["literal_inputs"].items():
        literal[path] = _file(path)
        _require(literal[path]["sha256"] == expected, "original source operand/IR changed")
    operand = Path(report["configuration"]["operand_directory"])
    for name in ("Lib.antt", "Scalar.antt"):
        _require(_file(operand / name)["sha256"] == selected["generated_inputs"]["leaf/specs/" + name]["sha256"],
                 "historical source operand differs from the selected leaf")
    source_root = Path(report["source_request"][0]).resolve(strict=True)
    source_files = {}
    for path in sorted(source_root.rglob("*")):
        if ".git" in path.relative_to(source_root).parts:
            continue
        if path.is_symlink() and not path.exists():
            raise CompositionError("broken symlink in historical source root: " + str(path))
        if path.is_file():
            resolved = path.resolve(strict=True)
            _require(resolved.is_relative_to(source_root), "historical source symlink escapes source root: " + str(path))
            _require(len(source_files) < 256 and resolved.stat().st_size <= 1048576,
                     "historical scalar source snapshot exceeds bounded profile")
            source_files[str(path.relative_to(source_root))] = _file(path)
    relations = []
    for relation in report["relations"]:
        project, imported = Path(relation["project"]), Path(relation["imported_package"])
        generated = {name: _file(project / name) for name in relation["generated_inputs"]}
        imported_files = {name: _file(imported / name) for name in relation["imported_inputs"]}
        _require(all(item["sha256"] == relation["generated_inputs"][name] for name, item in generated.items())
                 and all(item["sha256"] == relation["imported_inputs"][name] for name, item in imported_files.items()),
                 "historical source proof operands changed")
        metadata = _read(project / "inputs.json")
        _require(metadata["source_contract"] == binding["contract"] and metadata["function_ir"] == original_function,
                 "source relation uses another full IR or typed contract")
        actual_contexts.append(metadata["ast_observation"]["context"])
        for buffer in metadata["ast_observation"]["parsed_buffers"]:
            path = (source_root / buffer["path"]).resolve(strict=True)
            _require(path.is_relative_to(source_root) and path.read_bytes() == base64.b64decode(buffer["base64"], validate=True),
                     "actual historical AST source bytes changed")
        terms = []
        checks = relation["checks"]
        _require(checks["elaboration"]["exit_code"] == 0, "historical source elaboration failed")
        for root, key in zip(SOURCE_ROOTS, ("both_kernels", "kernel:" + SOURCE_ROOTS[1], "kernel:" + SOURCE_ROOTS[2])):
            check = checks[key]
            _require(check["exit_code"] == 0 and _kernel_invocation(check["command"], (root,), "nat"),
                     "historical source check invocation differs")
            log = _file(check["log"])
            _require(log["sha256"] == check["log_sha256"], "historical source transcript changed")
            parsed = _parse_kernel_log(Path(check["log"]).read_text().rstrip(), (root,), exit_code=0, cache_count=1)
            term = parsed["terms"][0]
            _require('(\\nat 4294967296)' in term["statement"] and (root == SOURCE_ROOTS[0]
                     or '"Rattle.leaf.specs.source" p0' in term["statement"]), "source domain or operand changed")
            terms.append({**term, "log": log})
        relations.append({"generated_inputs": generated, "imported_inputs": imported_files, "terms": terms,
                          "cache": {str(p.relative_to(project / "proof-cache")): _file(p)
                                    for p in sorted((project / "proof-cache").rglob("*")) if p.is_file()}})
    _require(relations and expected_contexts and sorted(actual_contexts) == sorted(expected_contexts),
             "historical source relation omitted or changed observing contexts")
    return {"receipt": _file(receipt_path), "report": report_file,
            "observing_producer": receipt["implementation_head"], "implementation": report["implementation"],
            "source_binding": report["source_binding"], "source_options": report["source_options"],
            "literal_inputs": literal, "source_root_files": source_files,
            "source_request_files": [_file(path) for path in report["source_request"][1:]], "relations": relations,
            "current_assessor_validation": False,
            "scope": "historical 8fb observing context and checked operands; not reexecuted/current under a later issue15 implementation"}


def _interface_snapshot(*, positive_run, kernel_audit, rattle_root, program_plan, program_run,
                        object_plan, object_run, model_kernel_run, function_records,
                        object_files, source_operand_receipt, runtime_inputs, abi, external_models):
    selected = _snapshot(positive_run, kernel_audit, rattle_root, abi, external_models)
    program, pplan = _packet(program_plan, program_run, PROGRAM_ROOTS, 41)
    decoder, oplan = _packet(object_plan, object_run, OBJECT_ROOTS, 57)
    _require(pplan["original_context"]["crates"] == oplan["original_context"]["quoted_crates"]
             == len(selected["program"]["ordered_quoted_crates"]) == 16
             and pplan["original_context"]["main"] == oplan["original_context"]["main"] == selected["program"]["main"],
             "Program/Object contexts differ")
    coretext = Path(pplan["candidate_corefile"]["file"]).read_text()
    crates_line = next(line for line in coretext.splitlines() if line.startswith('"Own17Program.crates" = '))
    _require(re.findall(r'"(Quoted-[^"]+)\.code"', crates_line) == selected["program"]["ordered_quoted_crates"],
             "closed Program uses another ordered crate context")
    _require(any(_file(function_records) == item for item in program["references"].values()),
             "full function records were not captured by the checked Program producer")
    functions = _function_spans(function_records, selected["artifacts"]["calls.mir"],
                                program["actual_scoped_terms"]["terms"])
    _require(functions["main"]["id"] == selected["program"]["main"]
             and all(f["envelope_main"] == selected["program"]["main"] for f in functions.values()),
             "selected function/envelope entry differs from checked Program")
    objects, identities = {}, []
    for path in object_files:
        role = Path(path).stem
        _require(role in ("calls", "bridge", "leaf") and role not in objects, "selected objects must be unique calls/bridge/leaf files")
        model = reify_object(path)
        identity = _file(path)
        recorded = oplan["actual_artifacts"].get(identity["path"])
        _require(recorded is not None and identity["sha256"] == recorded["sha256"]
                 and identity["size"] == recorded["bytes"], "Object is not from the checked decoder input")
        candidates = [item for item in decoder["references"].values()
                      if Path(item["path"]).name == role + ".candidate.json"]
        _require(len(candidates) == 1 and _read(candidates[0]["path"]) == model,
                 "complete decoded Object candidate differs from checked producer")
        objects[role] = model
        identities.append(identity)
    _require(set(objects) == {"calls", "bridge", "leaf"}, "all three complete Objects are required")
    matrix = object_boundary_matrix(objects, [f["id"] for f in functions.values()])
    _require(matrix["counts"] == {"definitions": 29, "imports": 11, "blocks": 8, "unresolved_imports": 9}
             and not matrix["runtime_start_defined"], "selected full Object boundary changed")
    sources, roots, bindings, edges = _header_goals(objects, functions)
    model = _kernel_run(model_kernel_run, MODEL_ROOTS, "model-cache")
    model_state = _read(Path(model_kernel_run) / "status.json")
    _require(model_state["before"]["own_model"] == selected["owned_model"]["sha256"], "ABI model checked another source")
    historical = _historical_source(source_operand_receipt, selected)
    return {"selected": selected, "program_component": program, "object_component": decoder,
            "ABI_component": model, "historical_source_component": historical,
            "function_records": _file(function_records), "functions": functions, "objects": objects,
            "ordered_object_files": identities, "runtime_inputs": [_file(path) for path in runtime_inputs],
            "matrix": matrix, "typed_bindings": bindings, "internal_edges": edges,
            "requested_bridge_roots": roots, "goal_sources": sources, "implementation": _implementation()}


def prepare_interface_composition(*, directory, positive_run, kernel_audit, rattle_root,
                                  program_plan, program_run, object_plan, object_run,
                                  model_kernel_run, function_records, object_files,
                                  source_operand_receipt, runtime_inputs=(), abi=SelectedAbi(), external_models=None):
    """Consume scoped checks, retain complete boundaries, emit UNCHECKED typed goals.

    ``runtime_inputs`` are ordered, opaque additional inputs, not runtime
    witnesses. Foreign C++ unwinding/assembly/interfaces stay unsupported.
    No CanLink, Object origin or executable correctness outcome is constructed.
    """
    arguments = dict(positive_run=positive_run, kernel_audit=kernel_audit, rattle_root=rattle_root,
                     program_plan=program_plan, program_run=program_run, object_plan=object_plan, object_run=object_run,
                     model_kernel_run=model_kernel_run, function_records=function_records, object_files=list(object_files),
                     source_operand_receipt=source_operand_receipt, runtime_inputs=list(runtime_inputs), abi=abi,
                     external_models={} if external_models is None else external_models)
    before = _interface_snapshot(**arguments)
    directory = Path(directory).absolute()
    protected = [Path(path).resolve() for path in (rattle_root, positive_run, program_run, object_run, model_kernel_run)]
    protected.extend(Path(item["path"]).resolve().parent for item in before["ordered_object_files"])
    _require(not any(directory.resolve().is_relative_to(path) or path.is_relative_to(directory.resolve()) for path in protected),
             "interface output overlaps existing input workspace")
    directory.mkdir(parents=True, exist_ok=False)
    for name, text in before["goal_sources"].items():
        (directory / name).write_text(text)
    report = {"schema_version": 1, "kind": "selected-native-interface-preparation", "outcome": "unproved",
              "applicability": "conditional", "inputs": before,
              "requested_bridge_roots": before["requested_bridge_roots"], "checked_bridge_roots": [],
              "generated_sources": {name: _file(directory / name) for name in before["goal_sources"]},
              "boundary_matrix": before["matrix"], "obligation_gaps": dict(GAPS), "proof_jobs_run": False,
              "scope": SCOPE}
    _require(_interface_snapshot(**arguments) == before, "interface inputs changed during preparation")
    (directory / "report.json").write_text(json.dumps(report, sort_keys=True, indent=2) + "\n")
    return report


def revalidate_interface_composition(report, **arguments):
    """Recompute all current host inputs; preserve historical source and whole failures."""
    _require(isinstance(report, dict) and report.get("kind") == "selected-native-interface-preparation"
             and report.get("schema_version") == 1, "unknown interface composition report")
    try:
        arguments = dict(arguments)
        arguments.setdefault("runtime_inputs", ())
        arguments.setdefault("abi", SelectedAbi())
        arguments.setdefault("external_models", {})
        if arguments["external_models"] is None:
            arguments["external_models"] = {}
        arguments["object_files"] = list(arguments["object_files"])
        arguments["runtime_inputs"] = list(arguments["runtime_inputs"])
        inputs = report["inputs"]
        # Cheap explicit refusals precede the complete expensive cache replay.
        # They do not turn snapshot equality into a semantic witness.
        _require(report.get("outcome") == "unproved" and report.get("applicability") == "conditional"
                 and report.get("scope") == SCOPE and report.get("checked_bridge_roots") == []
                 and report.get("proof_jobs_run") is False and report.get("obligation_gaps") == GAPS,
                 "report promotes or drops an unproved boundary")
        _require(report.get("boundary_matrix") == inputs["matrix"]
                 and report.get("requested_bridge_roots") == inputs["requested_bridge_roots"],
                 "report changed its complete boundaries or requested goals")
        _require(inputs["implementation"] == _implementation(), "interface implementation changed")
        _require(type(arguments["abi"]) is SelectedAbi and arguments["abi"] == SelectedAbi(), "unsupported ABI")
        _require([_file(path) for path in arguments["object_files"]] == inputs["ordered_object_files"]
                 and [_file(path) for path in arguments["runtime_inputs"]] == inputs["runtime_inputs"],
                 "object order or runtime inputs changed")
        _require({name: _file(path) for name, path in sorted(arguments["external_models"].items())}
                 == inputs["selected"]["external_models"], "external model inputs changed")
        current = _interface_snapshot(**arguments)
        matches = (report.get("inputs") == current and report.get("boundary_matrix") == current["matrix"]
                   and report.get("requested_bridge_roots") == current["requested_bridge_roots"]
                   and report.get("checked_bridge_roots") == [] and report.get("obligation_gaps") == GAPS
                   and report.get("outcome") == "unproved" and report.get("proof_jobs_run") is False
                   and set(report["generated_sources"]) == set(current["goal_sources"])
                   and all(_file(item["path"]) == item and Path(item["path"]).read_text() == current["goal_sources"][name]
                           for name, item in report["generated_sources"].items()))
    except (CompositionError, OSError, ValueError, KeyError, StopIteration, TypeError, IndexError):
        matches = False
    return {"current": matches, "outcome": "unproved", "applicability": "conditional", "checked_bridge_roots": [],
            "reason": "retained scoped components and host inputs current; new bridge unchecked" if matches else
                      "source/Program/Object/runtime/link/ABI/model/proof/implementation inputs changed"}


def boundary_summary_from_object_matrix(matrix, *, selected_abi=None):
    """Translate ``object_boundary_matrix`` into explicit 4-category boundaries and trust lists.

    Unresolved imports and missing internal native bodies remain explicitly
    recorded and are never placed into ``trusted_external_components``.
    """
    _require(isinstance(matrix, dict) and "imports" in matrix and "ordered_objects" in matrix,
             "expected object_boundary_matrix dictionary")
    abi_profile = RATTLE_X86_64_LINUX_ABI if selected_abi is None else abi_profile_from_selected(selected_abi)
    unresolved_dependencies = []
    unproved_internal_functions = []
    for row in matrix["imports"]:
        if row.get("provider") is not None:
            continue
        declaration = row["declaration"]
        symbol_name = bytes(declaration["name"]).decode("utf-8", errors="replace")
        entry = {
            "consumer": row["object"],
            "symbol": symbol_name,
            "raw_symbol": declaration["symbol"],
            "treatment": row["treatment"],
        }
        if "missing internal native body" in row["treatment"]:
            unproved_internal_functions.append(entry)
        else:
            unresolved_dependencies.append(entry)
    unresolved_targets = [
        {"object": target["object"], "kind": target["kind"], "target": target["target"],
         "treatment": target["treatment"]}
        for target in matrix.get("targets", []) if not target.get("definition_present", False)
    ]
    return {
        "kind": "object-matrix-boundary-summary",
        "outcome": "unproved",
        "applicability": "conditional",
        "unconditional_proved": False,
        "abi_fingerprint": abi_profile.fingerprint(),
        "ordered_objects": list(matrix["ordered_objects"]),
        "runtime_start_defined": bool(matrix.get("runtime_start_defined", False)),
        "unresolved_dependencies": unresolved_dependencies,
        "unresolved_targets": unresolved_targets,
        "unproved_internal_functions": unproved_internal_functions,
        "trusted_external_components": [],
        "boundaries": normalize_boundary_status_map(),
    }
