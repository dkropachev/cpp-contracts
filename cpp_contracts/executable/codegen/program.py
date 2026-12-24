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
    for path in cache.glob("Quoted-*.oantt"):
        if not re.fullmatch(re.escape(library) + r"(?:\.piece'[0-9]+)?", path.stem):
            continue
        with path.open("rb") as stream:
            for label, expected in (("module", path.stem), ("library", library)):
                line = next((line for line in stream if line.startswith(f"--@ {label} ".encode())), b"")
                if line.decode().strip() != f"--@ {label} {expected}":
                    raise BackendError("unexpected quotation module or library")
            interface = json.loads(next((line[14:] for line in stream if line.startswith(b"--@ interface ")), b""))
        for export in interface["exports"]:
            if export["spelling"] != "code" or export["pub"] is not True:
                continue
            index = export["global"]
            if type(index) is not int or not 0 <= index < len(interface["globals"]):
                raise BackendError("invalid quotation export")
            item = interface["globals"][index]
            name = path.stem + ".code"
            if (item["kernel"] != {"def": name} or item["name"] != "code" or item["kind"] != "def"
                    or item["axiom"] is not False or item["private"] is not False):
                raise BackendError("invalid quoted code definition")
            definitions.append(name)
    if len(definitions) != 1:
        raise BackendError("missing or ambiguous quoted code definition")
    return definitions[0]


def _statement(cache, mir):
    layers = mir["layer_match"]["ordered_layers"]
    if not layers or layers[0]["lower"] is not None or mir["main"] != mir["layer_match"]["main"]:
        raise BackendError("inconsistent Program main")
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


def _same_inputs(dev, command, inputs):
    # The execution roots differ. Compare ordered cache arguments and every
    # relative filename and file digest beneath them, including ignored files.
    return (dev is not None and dev["run"]["command"] == command
            and dev["inputs"].keys() == inputs.keys()
            and all(dev["inputs"][name]["files"] == item["files"] for name, item in inputs.items()))


def check_program(graph, root, mir, tools, directory, *, dev=None):
    caches = kernel_cache_closure(graph)["kernel_inputs"]
    inputs = input_snapshot(root, {"inputs": caches})
    command = _command(tools.antt_core.resolve(), caches)
    shared = _same_inputs(dev, command, inputs)
    if shared:
        # Keep the real working directory and log. Read the statement against
        # this preset's own MIR and quotation modules even on a match.
        run = dev["run"]
    else:
        run = invoke(command, root, directory / "program.log", timeout=tools.timeout)
        (directory / "program-run.json").write_text(json.dumps(run, indent=2) + "\n")
    parsed = _read(root, caches, mir, run)
    if inputs != input_snapshot(root, {"inputs": caches}):
        raise BackendError("Program inputs changed during kernel check")
    program = {"run": run, "inputs": inputs, "result": parsed}
    if shared:
        program["reused_from"] = "dev"
    return program


def require_current_program(backend, graph, core, mir, *, dev=None):
    root = Path(backend["execution_root"])
    caches = kernel_cache_closure(graph)["kernel_inputs"]
    program = backend.get("program")
    if not program or program["inputs"] != input_snapshot(root, {"inputs": caches}):
        raise BackendError("missing or changed Program inputs")
    run = program["run"]
    command = _command(core["file"], caches)
    if "reused_from" in program:
        if (program["reused_from"] != "dev" or not _same_inputs(dev, command, program["inputs"])
                or run != dev["run"]):
            raise BackendError("changed shared Program evidence")
    elif run["cwd"] != str(root):
        raise BackendError("changed Program evidence")
    if (run["command"] != command
            or sha256(core["file"]) != core["sha256"]
            or run["status"] != ("checked" if run["exit_code"] == 0 else "unproved")
            or program["result"] != _read(root, caches, mir, run)):
        raise BackendError("changed Program evidence")
