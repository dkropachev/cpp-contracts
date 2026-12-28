"""Check the printed Program context against the selected MIR and quotation modules."""

import json
from pathlib import Path
import re

from cpp_contracts.verification.check import file_hash, invoke
from ..constructive_logic import (
    ConstructiveIsolationError,
    has_upstream_axiom_modules,
    prepare_constructive_caches,
    verify_constructive_isolation,
)
from .actions import BackendError, input_snapshot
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


def _read(root, caches, mir, run, *, verdict_cache=None):
    parsed = kernel_observations(Path(run["log"]).read_bytes(), directories=caches,
                                 roots=["Program.theorem"], whole_exit=run["exit_code"])
    if parsed["raw_log_sha256"] != run["log_sha256"]:
        raise BackendError("Program transcript changed")
    if parsed["kernel_exit"] != 0 or parsed["global_rejection"]:
        raise BackendError("Program dual-kernel check failed global axiom guard; exit 0 with zero axioms is required")
    quote_cache = root / (verdict_cache if verdict_cache is not None else caches[-1])
    if parsed["root_records"][0]["statement"] != _statement(quote_cache, mir):
        raise BackendError("Program statement differs from the selected MIR context")
    return parsed


def _same_inputs(
    dev,
    core_file,
    caches,
    inputs,
    *,
    root=None,
    antt_root=None,
    core_binary=None,
    antt_binary=None,
    expected_antt_library=None,
):
    # The execution roots differ. Compare ordered cache arguments and every
    # relative filename and file digest beneath them, including ignored files.
    if dev is None or not isinstance(dev, dict):
        return False
    isolation = dev.get("constructive_isolation")
    if isolation is not None:
        if not isinstance(isolation, dict) or not isinstance(isolation.get("effective_caches"), list):
            return False
        effective = isolation["effective_caches"]
        if antt_root is None:
            return False
        if isolation.get("overlay", {}).get("antt_root") != str(Path(antt_root).resolve(strict=True)):
            return False
        if root is not None:
            try:
                verify_constructive_isolation(
                    isolation,
                    root=root,
                    original_caches=caches,
                    antt_root=antt_root,
                    core_binary=core_binary if core_binary is not None else core_file,
                    antt_binary=antt_binary,
                    expected_antt_library=expected_antt_library,
                )
            except (BackendError, ConstructiveIsolationError):
                return False
    else:
        if root is not None:
            try:
                if has_upstream_axiom_modules(root, caches):
                    return False
            except ConstructiveIsolationError:
                return False
        effective = list(caches)
    command = _command(core_file, effective)
    return (dev.get("run", {}).get("command") == command
            and dev.get("inputs", {}).keys() == inputs.keys()
            and all(dev["inputs"][name]["files"] == item["files"] for name, item in inputs.items()))


def check_program(graph, root, mir, tools, directory, *, dev=None):
    caches = kernel_cache_closure(graph)["kernel_inputs"]
    inputs = input_snapshot(root, {"inputs": caches})
    core_file = tools.antt_core.resolve()
    antt_root = getattr(tools, "antt_root", None)
    antt_bin = getattr(tools, "antt", None)
    shared = _same_inputs(
        dev, core_file, caches, inputs,
        root=root, antt_root=antt_root, core_binary=core_file, antt_binary=antt_bin,
    )
    if shared:
        # Keep the real working directory and log. Read the statement against
        # this preset's own MIR and quotation modules even on a match.
        run = dev["run"]
        isolation = dev.get("constructive_isolation")
        effective_caches = isolation["effective_caches"] if isolation is not None else list(caches)
    else:
        try:
            needs_isolation = has_upstream_axiom_modules(root, caches)
        except ConstructiveIsolationError as error:
            raise BackendError(str(error)) from error
        if needs_isolation:
            try:
                effective_caches, isolation = prepare_constructive_caches(
                    root, caches, tools=tools, output_directory=Path(directory) / "constructive-logic",
                    roots=["Program.theorem"],
                )
            except ConstructiveIsolationError as error:
                raise BackendError(str(error)) from error
        else:
            effective_caches, isolation = list(caches), None
        command = _command(core_file, effective_caches)
        run = invoke(command, root, directory / "program.log", timeout=tools.timeout)
        (directory / "program-run.json").write_text(json.dumps(run, indent=2) + "\n")
    parsed = _read(root, effective_caches, mir, run, verdict_cache=caches[-1])
    if inputs != input_snapshot(root, {"inputs": caches}):
        raise BackendError("Program inputs changed during kernel check")
    if isolation is not None:
        try:
            verify_constructive_isolation(
                isolation,
                root=root,
                original_caches=caches,
                antt_root=antt_root,
                core_binary=core_file,
                antt_binary=antt_bin,
            )
        except ConstructiveIsolationError as error:
            raise BackendError(str(error)) from error
    program = {"run": run, "inputs": inputs, "result": parsed}
    if isolation is not None:
        program["constructive_isolation"] = isolation
    if shared:
        program["reused_from"] = "dev"
    return program


def require_current_program(
    backend,
    graph,
    core,
    mir,
    *,
    dev=None,
    antt_root=None,
    antt_binary=None,
    expected_antt_library=None,
):
    root = Path(backend["execution_root"])
    caches = kernel_cache_closure(graph)["kernel_inputs"]
    program = backend.get("program")
    if (not isinstance(program, dict) or "inputs" not in program
            or program["inputs"] != input_snapshot(root, {"inputs": caches})):
        raise BackendError("missing or changed Program inputs")
    run = program.get("run")
    if (not isinstance(run, dict) or not isinstance(core, dict)
            or not {"command", "cwd", "status", "exit_code"} <= set(run)
            or not {"file", "sha256"} <= set(core)):
        raise BackendError("changed Program evidence")
    isolation = program.get("constructive_isolation")
    if isolation is not None:
        if antt_root is None:
            raise BackendError("constructive-isolated Program verification requires explicit pinned antt_root")
        try:
            verify_constructive_isolation(
                isolation,
                root=root,
                original_caches=caches,
                antt_root=antt_root,
                core_binary=core,
                antt_binary=antt_binary,
                expected_antt_library=expected_antt_library,
            )
        except ConstructiveIsolationError as error:
            raise BackendError(str(error)) from error
        effective_caches = isolation["effective_caches"]
    else:
        try:
            if has_upstream_axiom_modules(root, caches):
                raise BackendError("Program check over seplogic cache requires constructive isolation")
        except ConstructiveIsolationError as error:
            raise BackendError(str(error)) from error
        effective_caches = list(caches)
    command = _command(core["file"], effective_caches)
    if "reused_from" in program:
        if (program["reused_from"] != "dev"
                or not _same_inputs(
                    dev, core["file"], caches, program["inputs"],
                    root=root, antt_root=antt_root, core_binary=core,
                    antt_binary=antt_binary, expected_antt_library=expected_antt_library,
                )
                or run != dev["run"]
                or isolation != dev.get("constructive_isolation")):
            raise BackendError("changed shared Program evidence")
    elif run["cwd"] != str(root):
        raise BackendError("changed Program evidence")
    if (run["command"] != command
            or file_hash(core["file"]) != core["sha256"]
            or type(run["exit_code"]) is not int
            or run["exit_code"] != 0
            or run["status"] != "checked"
            or program.get("result") != _read(root, effective_caches, mir, run, verdict_cache=caches[-1])):
        raise BackendError("changed Program evidence")
