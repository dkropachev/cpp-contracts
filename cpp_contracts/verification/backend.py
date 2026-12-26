"""Constrained, source-bound settings for a proved whole-program verdict.

Presets select the pinned compiler's policy, not an assertion about which
optimizations succeeded. Function-level generator fallback remains possible.
"""

from dataclasses import asdict, dataclass
import json
import re
from pathlib import Path

from cpp_contracts.inventory.extract import digest


@dataclass(frozen=True)
class BackendConfig:
    preset: str = "dev"
    whole_program: bool = False
    fallback: bool = False

    def __post_init__(self):
        if (type(self.preset) is not str or self.preset not in {"dev", "o3"}
                or type(self.whole_program) is not bool or type(self.fallback) is not bool
                or (self.whole_program and self.preset != "o3")):
            raise ValueError("backend requires dev/o3, explicit booleans, and whole_program only with o3")


def backend_identity(config):
    if type(config) is not BackendConfig:
        raise ValueError("backend requires a concrete immutable BackendConfig")
    # Revalidate even a frozen instance reconstructed without its constructor.
    config.__post_init__()
    value = {"protocol_version": 1, **asdict(config),
             "passes": "pinned-rattle-" + config.preset + "-preset",
             "pass_selection": "compiler preset only; no arbitrary pass overrides",
             "compilation": "proved whole-program verdict",
             "function_codegen_fallback": "permitted by the pinned preset, including baseline"}
    return {**value, "fingerprint": digest(value)}


def rattle_build_file(config):
    backend_identity(config)
    return ('load("@rattle//bazel:rules.bzl", "rattle_binary")\n'
            'rattle_binary(name = "checked", deps = ["@rattle//library/std"], tags = ["no-cache"], '
            'o3 = ' + str(config.preset == "o3") + ', whole_program = ' + str(config.whole_program)
            + ', fallback = ' + str(config.fallback) + ')\n')


def rattle_module_file(rattle_root):
    return ('bazel_dep(name = "rattle")\nlocal_path_override(module_name = "rattle", path = '
            + json.dumps(str(Path(rattle_root).resolve())) + ')\n')


DEFAULT_BACKEND = BackendConfig()
RATTLE_BUILD_FILE = rattle_build_file(DEFAULT_BACKEND)
# Earlier installed adapters emitted precisely this safe, proved default rule.
# Only the core's pre-check finalizer accepts it and replaces its implicit flags.
LEGACY_BUILD_FILE = ('load("@rattle//bazel:rules.bzl", "rattle_binary")\n'
                     'rattle_binary(name = "checked", deps = ["@rattle//library/std"])\n')


def validate_verdict_action_graph(path, config, *, package="", require_no_cache=False):
    """Check selected options in the actual retained Bazel action graph.

    This validates capture association; it is not a theorem or build verdict.
    The full graph is retained for downstream input/runtime composition work.
    """
    backend_identity(config)
    if package and not re.fullmatch(r"[a-f0-9]{64}", package):
        raise ValueError("expected the exact proof binding as the Bazel package")
    label = f"//{package}:checked"
    output_suffix = "/bin/" + (package + "/" if package else "") + "checked.verdict"
    graph = json.loads(Path(path).read_text())
    targets = {str(target["id"]): target["label"] for target in graph.get("targets", [])}
    checked = [action for action in graph.get("actions", [])
               if targets.get(str(action.get("targetId"))) == label]
    if require_no_cache:
        for action in checked:
            if action.get("mnemonic", "").startswith("Rattle") and not any(
                    item.get("key") == "no-cache" for item in action.get("executionInfo", [])):
                raise ValueError("checked Rattle action lacks no-cache: " + action["mnemonic"])
    actions = [action for action in checked if action.get("mnemonic") == "RattleVerdict"]
    if len(actions) != 1:
        raise ValueError("action graph must contain exactly the selected checked verdict")
    action = actions[0]
    arguments = action.get("arguments", [])
    if (not isinstance(arguments, list) or not all(isinstance(arg, str) for arg in arguments)
            or len(arguments) < 2 or arguments[1] != "verdict"
            or any(arg in {"--unproved", "--axiom", "--unproved-module", "--baseline", "--mir"}
                   or arg.startswith(("--axiom=", "--unproved", "--baseline=")) for arg in arguments)):
        raise ValueError("selected action is not the required proved executable verdict")
    for flag, expected in (("-O3", config.preset == "o3"), ("--whole-program", config.whole_program),
                           ("--no-fallback", not config.fallback)):
        if arguments.count(flag) != int(expected):
            raise ValueError("verdict options do not match selected backend: " + flag)
    if arguments.count("--output") != 1:
        raise ValueError("verdict must identify its executable output")
    index = arguments.index("--output") + 1
    if index == len(arguments) or not arguments[index].startswith("bazel-out/") or not arguments[index].endswith(output_suffix):
        raise ValueError("verdict output does not match the selected checked artifact")
    return {"target": label, "mnemonic": "RattleVerdict", "arguments": arguments,
            "environment_variables": action.get("environmentVariables", []),
            "output": arguments[index], "configuration_id": action.get("configurationId"),
            "action_key": action.get("actionKey")}
