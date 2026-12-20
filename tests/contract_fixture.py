"""Explicit reviewed binding updates shared by source-policy fixtures."""

import json

from cpp_contracts.contracts.sidecars import binding


def refresh_bindings(root, report, *, ready=False):
    # Preserve annotations and the historical baseline. Only the current
    # fixture bindings receive the explicit simulated review update.
    grouped = {}
    for profile in report["profiles"]:
        for entry in profile["functions"]:
            item = grouped.setdefault(entry["id"], (entry, {}))
            item[1][profile["id"]] = {**{key: entry[key] for key in ("source_fingerprint", "dependency_fingerprint")},
                                       "input_fingerprint": profile["input_fingerprint"]}
    for path in root.glob("*.contracts.hpp"):
        lines = path.read_text().splitlines()
        for index, line in enumerate(lines):
            if line.startswith("//@ bind "):
                payload = json.loads(line.removeprefix("//@ bind "))
                entry, profiles = grouped[payload["id"]]
                lines[index] = "//@ bind " + json.dumps({**binding(entry), "profiles": profiles,
                                                        "toolchain": report["toolchain"]["lock_fingerprint"]}, sort_keys=True)
        text = "\n".join(lines) + "\n"
        if ready:
            text = text.replace("//@ status pending", "//@ status ready\n//@ requires true\n//@ ensures true\n//@ throws false\n//@ modifies nothing")
        path.write_text(text)
