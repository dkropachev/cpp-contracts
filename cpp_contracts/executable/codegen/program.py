"""Check the printed Program context against the selected MIR and quotation modules."""

import json
from pathlib import Path
import re

from cpp_contracts.verification.check import invoke
from .actions import BackendError, input_snapshot, sha256
from .closure import kernel_cache_closure
from .transcript import kernel_observations


def _quoted(cache, layer):
    library = "Quoted-" + layer["crate"]
    if layer["lower"] is not None:
        library += f'-lower{layer["lower"]}'
    definitions = []
    # The last piece of a large quotation can own its public code definition.
    for path in sorted(cache.glob("Quoted-*.oantt")):
        if not re.fullmatch(re.escape(library) + r"(?:\.piece'[0-9]+)?", path.stem):
            continue
        try:
            lines = path.read_bytes().splitlines()
            for label, expected in (("module", path.stem), ("library", library)):
                prefix = f"--@ {label} ".encode()
                matches = [line for line in lines if line.startswith(prefix)]
                if len(matches) != 1 or matches[0].decode().strip() != f"--@ {label} {expected}":
                    raise BackendError("unexpected quotation module or library")
            interfaces = [line[14:] for line in lines if line.startswith(b"--@ interface ")]
            if len(interfaces) != 1:
                raise BackendError("missing or duplicate quotation interface")
            interface = json.loads(interfaces[0])
            if (not isinstance(interface, dict) or not isinstance(interface.get("exports"), list)
                    or not isinstance(interface.get("globals"), list)):
                raise BackendError("invalid quotation interface")
            exports = interface["exports"]
            globals_ = interface["globals"]
        except (json.JSONDecodeError, UnicodeDecodeError) as error:
            raise BackendError("invalid quotation interface") from error
        for export in exports:
            if not isinstance(export, dict) or export.get("spelling") != "code" or export.get("pub") is not True:
                continue
            index = export.get("global")
            if type(index) is not int or not 0 <= index < len(globals_):
                raise BackendError("invalid quotation export")
            item = globals_[index]
            name = path.stem + ".code"
            if (not isinstance(item, dict) or item.get("kernel") != {"def": name}
                    or item.get("name") != "code" or item.get("kind") != "def"
                    or item.get("axiom") is not False or item.get("private") is not False):
                raise BackendError("invalid quoted code definition")
            definitions.append(name)
    if len(definitions) != 1:
        raise BackendError("missing or ambiguous quoted code definition")
    return definitions[0]


def _statement(cache, mir):
    layers = mir["layer_match"]["ordered_layers"]
    if (not layers or layers[0]["lower"] is not None
            or type(mir.get("main")) is not int or mir["main"] < 0
            or type(mir.get("max_type_depth")) is not int or mir["max_type_depth"] < 0
            or mir["main"] != mir["layer_match"]["main"]):
        raise BackendError("inconsistent Program main")
    seen_layers = set()
    for layer in layers:
        key = (layer["crate"], layer["lower"])
        if key in seen_layers:
            raise BackendError("duplicate quoted Program layer")
        seen_layers.add(key)
    crate = layers[0]["crate"]
    code = '("RattleGenerated.Terms.nil" {0} "RattleGuarantees.Crates.CrateCode")'
    for layer in reversed(layers):
        code = ('("RattleGenerated.Terms.cons" {0} "RattleGuarantees.Crates.CrateCode" '
                f'"{_quoted(cache, layer)}" {code})')
    target = '"RattleSpecs.ThisTarget.targeting" "RattleLanguage.Target.x86_64"'
    return ('"Program.theorem" {𝓁} : let unnamed-variable : "RattleSpecs.ThisTarget.ThisTarget" = '
            f'{target} in "RattleGuarantees.Verified.IsVerified" {{0, 0}} "RattleLanguage.Target.x86_64" '
            f'record {{max_type_depth = \\nat {mir["max_type_depth"]}}} "RattleLinux.SystemCalls.linux_calls" '
            '"RattleLinuxInputs.Inputs.Inputs" "RattleLinuxInputs.Inputs.linux_loader" '
            f'{code} (\\nat {mir["main"]}) ("Rattle-{crate}-contracts.main-guarantee" {{𝓁}} ({target}))')


def _command(core, caches):
    return [str(core), "--kernel", "both", "-j", "4", "--process-memory", "10GiB",
            "--step-limit", "200000000", "--allow-native-ext", "nat,list,char,string",
            "--show", "Program.theorem", *caches]


def _read(root, caches, mir, run):
    parsed = kernel_observations(Path(run["log"]).read_bytes(), directories=caches,
                                 roots=["Program.theorem"], whole_exit=run["exit_code"])
    if parsed["raw_log_sha256"] != run["log_sha256"]:
        raise BackendError("Program transcript changed")
    if parsed["root_records"][0]["statement"] != _statement(root / caches[-1], mir):
        raise BackendError("Program statement differs from the selected MIR context")
    return parsed


def check_program(graph, root, mir, tools, directory):
    caches = kernel_cache_closure(graph)["kernel_inputs"]
    inputs = input_snapshot(root, {"inputs": caches})
    run = invoke(_command(tools.antt_core.resolve(), caches), root, directory / "program.log",
                 timeout=tools.timeout)
    (directory / "program-run.json").write_text(json.dumps(run, indent=2) + "\n")
    parsed = _read(root, caches, mir, run)
    if inputs != input_snapshot(root, {"inputs": caches}):
        raise BackendError("Program inputs changed during kernel check")
    return {"run": run, "inputs": inputs, "result": parsed}


def require_current_program(backend, graph, core, mir):
    root = Path(backend["execution_root"])
    caches = kernel_cache_closure(graph)["kernel_inputs"]
    program = backend.get("program")
    if (not isinstance(program, dict) or "inputs" not in program
            or program["inputs"] != input_snapshot(root, {"inputs": caches})):
        raise BackendError("missing or changed Program inputs")
    run = program.get("run")
    if (not isinstance(run, dict) or not isinstance(core, dict)
            or not {"command", "cwd", "status", "exit_code", "log", "log_sha256"} <= set(run)
            or not {"file", "sha256"} <= set(core)
            or run["command"] != _command(core["file"], caches) or run["cwd"] != str(root)
            or sha256(core["file"]) != core["sha256"]
            or type(run["exit_code"]) is not int
            or run["status"] != ("checked" if run["exit_code"] == 0 else "unproved")
            or program.get("result") != _read(root, caches, mir, run)):
        raise BackendError("changed Program evidence")
