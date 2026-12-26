"""Make a checked-call candidate from an actual generated scalar program.

This adapter only accepts the explicit u32, one-argument, observable-entry
shape used by the current selected pilot. Rattle must check the new leaf,
bridge and main; materialization itself establishes no semantic relation.
"""

import hashlib
import json
from pathlib import Path

from .boundaries import (
    AbiMismatchError,
    AbiProfile,
    CallSignature,
    RATTLE_X86_64_LINUX_ABI,
    U8_TYPE,
    U32_TYPE,
    lower_call_signature,
)
from .capture import CompositionError


_MAIN = "\n#[total]\nfn main() -> u8\n"
_HEADER = ('#![targets("x86_64-linux")]\n\n#[total]\n'
           'pub fn verified(p0: u32) -> u32\n'
           '    ensures { result ≡ specs.source p0 }\n')


def _hash(data):
    return hashlib.sha256(data).hexdigest()


def materialize_closed_calls(source_project, directory, *, wrong_leaf=False):
    """Retain the actual source-derived body, add a cross-crate call chain.

    `wrong_leaf` is a semantic negative: change the actual wrapping-add body
    while preserving its encoded IR/specification and all caller contracts.
    No theorem status is returned. A real fresh compiler check is required.
    """
    source_project = Path(source_project).resolve(strict=True)
    directory = Path(directory).absolute()
    resolved_dir = directory.resolve()
    if resolved_dir.is_relative_to(source_project) or source_project.is_relative_to(resolved_dir):
        raise CompositionError("call project must be outside the observed source project")
    result = json.loads((source_project / "result.json").read_bytes())
    manifest = json.loads((source_project / "manifest.json").read_bytes())
    if manifest.get("semantics") != "cpp-contracts.scalar-cpp23.v1":
        raise CompositionError("call adapter needs the selected scalar semantics")
    names = ["src/main.rt", "specs/Lib.antt", "specs/Scalar.antt", "proofs/Lib.antt", "MODULE.bazel"]
    captured = {}
    for name in names:
        path = source_project / name
        if path.is_symlink() or not path.is_file() or not path.resolve(strict=True).is_relative_to(source_project):
            raise CompositionError("observed generated input is missing or indirect: " + name)
        data = path.read_bytes()
        if result.get("generated_inputs", {}).get(name) != _hash(data):
            raise CompositionError("observed generated input differs from its source result: " + name)
        captured[name] = data
    program = captured["src/main.rt"].decode()
    if not program.startswith(_HEADER) or program.count(_MAIN) != 1:
        raise CompositionError("call adapter needs the explicit single-u32 observable-entry shape")
    leaf, entry = program.split(_MAIN)
    entry = _MAIN.lstrip("\n") + entry
    if entry.count("verified(41u32)") != 1 or "ensures { result ≡ specs.entry_status }" not in entry:
        raise CompositionError("call adapter needs the selected nonempty entry at input 41")
    leaf_spec = captured["specs/Lib.antt"].decode()
    if "entry_status = (source 41) % 256" not in leaf_spec or "Rattle.checked.specs" not in leaf_spec:
        raise CompositionError("entry specification does not select the observed source call")
    if wrong_leaf:
        if leaf.count("wrapping_add(1u32)") != 1:
            raise CompositionError("semantic negative needs the observed increment body")
        leaf = leaf.replace("wrapping_add(1u32)", "wrapping_add(2u32)")
    files = {
        "MODULE.bazel": captured["MODULE.bazel"],
        "leaf/src/lib.rt": (leaf + "\n").encode(),
        "leaf/specs/Lib.antt": leaf_spec.replace("Rattle.checked.specs", "Rattle.leaf.specs").encode(),
        "leaf/specs/Scalar.antt": captured["specs/Scalar.antt"],
        "leaf/proofs/Lib.antt": captured["proofs/Lib.antt"],
        "leaf/BUILD.bazel": b'load("@rattle//bazel:rules.bzl", "rattle_library")\nrattle_library(name = "leaf", deps = ["@rattle//library/std"])\n',
        "bridge/src/lib.rt": b'#![total]\n\npub fn forward(p0: u32) -> u32\n    ensures { result \xe2\x89\xa1 specs.source p0 }\n{\n    leaf::verified(p0)\n}\n',
        "bridge/specs/Lib.antt": b'pub from Rattle.leaf.specs use source\n',
        "bridge/proofs/Lib.antt": captured["proofs/Lib.antt"],
        "bridge/BUILD.bazel": b'load("@rattle//bazel:rules.bzl", "rattle_library")\nrattle_library(name = "bridge", deps = ["//leaf", "@rattle//library/std"])\n',
        "src/main.rt": ('#![targets("x86_64-linux")]\n\n' + entry.replace("verified(41u32)", "bridge::forward(41u32)")).encode(),
        "specs/Lib.antt": b'pub from Rattle.leaf.specs use entry_status\n',
        "proofs/Lib.antt": captured["proofs/Lib.antt"],
        # The entry specification imports leaf.entry_status directly. Its
        # module must be a declared dependency even though code calls bridge.
        "BUILD.bazel": b'load("@rattle//bazel:rules.bzl", "rattle_binary")\nrattle_binary(name = "calls", deps = ["//bridge", "//leaf", "@rattle//library/std"], o3 = False, whole_program = False, fallback = False)\n',
    }
    directory.mkdir(parents=True, exist_ok=False)
    for name, data in files.items():
        path = directory / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(data)
    report = {"kind": "source-derived-call-materialization", "schema_version": 1,
              "outcome": "unproved", "source_project": str(source_project),
              "source_binding": result.get("binding"), "source_manifest": manifest,
              "observed_inputs": {name: _hash(data) for name, data in captured.items()},
              "generated_inputs": {name: _hash(data) for name, data in files.items()},
              "specification_namespace_rebinding": {"from": "Rattle.checked.specs", "to": "Rattle.leaf.specs",
                  "rule": "module qualification only; actual encoded program and evaluator retained"},
              "variant": "wrong-leaf-body" if wrong_leaf else "retained-leaf-body",
              "call_chain": ["main", "bridge::forward", "leaf::verified"],
              "scope": "candidate cross-crate MIR contract composition; ABI/backend/process remain unproved"}
    for name, data in captured.items():
        if (source_project / name).read_bytes() != data:
            raise CompositionError("source-derived call inputs changed during materialization")
    (directory / "materialization.json").write_text(json.dumps(report, sort_keys=True, indent=2) + "\n")
    return report


def call_chain_abi_contract(abi: AbiProfile = RATTLE_X86_64_LINUX_ABI) -> dict:
    """Return the explicit ABI contract and call-edge lowerings for the 3-crate call chain.

    Validates that ``main -> bridge::forward -> leaf::verified`` satisfy the
    supplied x86-64 ABI contract without promoting materialization to proof.
    """
    if not isinstance(abi, AbiProfile):
        raise AbiMismatchError("call_chain_abi_contract requires an AbiProfile")
    if abi.target != "x86_64-linux" or abi.word_bits != 64 or abi.endianness != "little":
        raise AbiMismatchError("call chain requires little-endian 64-bit x86_64-linux ABI")
    signatures = {
        "main": CallSignature(parameters=(), return_type=U8_TYPE, variadic=False, noexcept=True),
        "bridge::forward": CallSignature(parameters=(U32_TYPE,), return_type=U32_TYPE, variadic=False, noexcept=True),
        "leaf::verified": CallSignature(parameters=(U32_TYPE,), return_type=U32_TYPE, variadic=False, noexcept=True),
    }
    lowerings = {name: lower_call_signature(sig, abi) for name, sig in signatures.items()}
    if lowerings["bridge::forward"] != lowerings["leaf::verified"]:
        raise AbiMismatchError("bridge::forward and leaf::verified ABI lowerings disagree")
    return {
        "kind": "call-chain-abi-contract",
        "outcome": "unproved",
        "abi": abi.to_dict(),
        "abi_fingerprint": abi.fingerprint(),
        "call_chain": ["main", "bridge::forward", "leaf::verified"],
        "signatures": {name: sig.to_dict() for name, sig in signatures.items()},
        "lowerings": lowerings,
    }
