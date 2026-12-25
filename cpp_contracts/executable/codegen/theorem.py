"""Compare the verdict's ordered theorem layers to the actual MIR units.

This is a structural check of the pinned Rattle serialization. It does not
verify the proof terms, the stored logic or the contents of packed bodies.
"""

import hashlib
from pathlib import Path

from ..encoding import checksum
from .actions import BackendError
from .mir import _Bytes, _items, mir_envelope


class _Proof(_Bytes):
    def text(self):
        try:
            return self.take(self.compact()).decode("utf8")
        except UnicodeDecodeError as error:
            raise BackendError("invalid theorem name") from error

    def flag(self):
        tag = self.word(1)
        if tag > 1:
            raise BackendError("invalid theorem flag")
        return bool(tag)

    def identifiers(self):
        return [self.word(8) for _ in range(self.compact())]

    def defined(self):
        edges = []
        for _ in range(self.compact()):
            identifier = self.word(8)
            self.text()
            edges.append((identifier, self.identifiers()))
        return edges

    def leveled(self):
        # prover/specs/Formats/Instances{Leveled,Scheme}.antt
        for _ in range(self.compact()):
            self.take(8)
            self.text()
            self.take(4)
            for _ in range(self.compact()):
                self.text()
            if self.flag():
                self.text()
            if self.flag():
                self.take(4)
                self.text()
            for _ in range(self.compact()):
                self.take(8)
                for _ in range(self.compact()):
                    self.take(10)
                    self.flag()
        for _ in range(2):
            self.take(self.compact() * 16)

    def named_ids(self):
        return [(self.word(8), self.text()) for _ in range(self.compact())]

    def boundaries(self, kind):
        # A sliced library can carry unused foreign and assembly declarations.
        # Record each exact span, even when it drops out of the final slice.
        records = []
        for _ in range(self.compact()):
            start = self.at
            item = {"kind": kind, "id": self.word(8), "name": self.text()}
            if kind == "assembly":
                self.packed()
                item["requires_avx512"] = self.flag()
                self.take(self.compact())
            else:
                item["has_linkage"] = self.flag()
                if item["has_linkage"]:
                    self.packed()
                    self.take(self.compact())
                self.text()
            records.append({**item, "offset": start, "size": self.at - start,
                            "sha256": hashlib.sha256(self.data[start:self.at]).hexdigest()})
        return records

    def layer(self):
        # prover/specs/Formats/Theorem.antt. Keep the original Unit bytes,
        # including the counts and every non-entry function and declaration.
        crate = self.text()
        start = self.at
        owners = {"function": [], "declaration": []}
        for kind, _, _, identifier, _, _, offset, _, _ in _items(self, 1):
            owners[kind].append((identifier, hashlib.sha256(self.data[offset:self.at]).hexdigest()))
        unit = self.data[start:self.at]
        for _ in range(self.compact()):
            self.take(8)
            self.text()
            self.flag()
        self.take(4)
        for _ in range(self.compact()):
            self.text()
        headers = self.defined()
        named = self.identifiers()
        self.packed()
        typed_depth = self.word(4) if self.flag() else None
        type_depth = self.word(4)
        self.leveled()
        used = [(self.word(8), self.word(8)) for _ in range(self.compact())]
        items = self.defined()
        sliced = self.flag()
        linked = self.named_ids()
        lower = self.word(4) if self.flag() else None
        boundaries = self.boundaries("assembly")
        inherited = self.named_ids()
        boundaries.extend(self.boundaries("foreign"))
        return {"crate": crate, "lower": lower, "offset": start, "size": len(unit),
                "unit_sha256": hashlib.sha256(unit).hexdigest(), "owners": owners,
                "items": items, "headers": headers, "named": named, "sliced": sliced,
                "used": used, "linked": linked, "inherited": inherited,
                "typed_depth": typed_depth, "type_depth": type_depth, "boundaries": boundaries}


def theorem_layers(path):
    """Read a complete CLI proof header and every lower and upper layer."""
    path = Path(path).resolve(strict=True)
    data = path.read_bytes()
    tail = int.from_bytes(data[-8:], "little")
    end = len(data) - 8 - tail
    if end < 8:
        raise BackendError("invalid theorem tail length")
    header, newline, rest = data[:end].partition(b"\n")
    fields = header.split(b" ")
    if (not newline or len(fields) != 3 or fields[0] != b"rattle" or fields[2] != b"proof"
            or not fields[1] or not fields[1].isascii()):
        raise BackendError("invalid theorem file header")
    # cli/rattle/src/proofs.rt stamped() uses Versions::none().
    versions = bytes(2)
    if rest[:18] != (10).to_bytes(8, "little") + versions + checksum(versions):
        raise BackendError("unexpected theorem versions")
    logic, separator, encoded = rest[18:].partition(b"\0")
    if not separator or not logic or any(line.lstrip().startswith(b"axiom:") for line in logic.splitlines()):
        raise BackendError("missing logic or additional theorem axioms")
    if len(encoded) < 8 or checksum(encoded[:-8]) != encoded[-8:]:
        raise BackendError("theorem header checksum differs")
    reader = _Proof(data[:end - 8])
    reader.at = end - len(encoded)
    # StoredInputs, followed by StoredIds (one Claim per identifier).
    for _ in range(6):
        for _ in range(reader.compact()):
            reader.text()
            reader.take(8)
    for _ in range(reader.compact()):
        reader.text()
    for _ in range(reader.compact()):
        reader.take(16)
        reader.take(reader.compact())
    layers = [reader.layer() for _ in range(reader.compact() + 1)]
    if any(layer["crate"] != layers[-1]["crate"] for layer in layers):
        raise BackendError("inconsistent theorem crate names")
    reader.packed()  # shared interface records
    if reader.take(reader.compact()) != data[end:end + min(tail, 16)] or reader.at != len(reader.data):
        raise BackendError("theorem interface prefix or header length differs")
    return {"path": str(path), "sha256": hashlib.sha256(data).hexdigest(),
            "compiler": fields[1].decode("ascii"), "logic_sha256": hashlib.sha256(logic).hexdigest(),
            "layers": layers, "outcome": "unproved"}


def _cut_to_slices(layers):
    """Mirror prover/src/link/slices.rt before computing the stack order."""
    pending, edges = [], {}
    for layer in layers:
        if layer["sliced"]:
            for identifier, dependencies in layer["items"] + layer["headers"]:
                edges.setdefault(identifier, []).extend(dependencies)
        else:
            pending.extend(layer["named"])
            pending.extend(identifier for identifier, _ in layer["used"])
    reached = set()
    while pending:
        identifier = pending.pop()
        if identifier not in reached:
            reached.add(identifier)
            pending.extend(edges.get(identifier, ()))
    for layer in layers:
        if layer["sliced"]:
            for kind, records in layer["owners"].items():
                layer["owners"][kind] = [row for row in records if row[0] in reached]
            own = {key for key, _ in layer["items"] if key in reached}
            layer["imports"] = {dep for key, deps in layer["items"] if key in own
                                for dep in deps if dep not in own}
        else:
            layer["imports"] = {key for key, _ in layer["used"]}
    selected = reached | {key for layer in layers for rows in layer["owners"].values() for key, _ in rows}
    for layer in layers:
        for record in layer["boundaries"]:
            if record["id"] in selected:
                raise BackendError("selected foreign or assembly boundary is unsupported: " + record["name"])


def _verdict_order(layers):
    """Stack the first ready layer, then reverse as verdict.rt mir_of does."""
    _cut_to_slices(layers)
    owners = {}
    for index, layer in enumerate(layers):
        for rows in (*layer["owners"].values(), layer["inherited"]):
            for identifier, _ in rows:
                owners.setdefault(identifier, set()).add(index)
    used = set().union(*(layer["imports"] for layer in layers))
    for layer in layers:
        for identifier, _ in layer["linked"]:
            if identifier in used and identifier not in owners:
                raise BackendError("missing linked theorem definition")
    waiting = {i: {owner for key in layer["imports"] for owner in owners.get(key, ()) if owner != i}
               for i, layer in enumerate(layers)}
    stacked = []
    while waiting:
        ready = next((i for i, deps in waiting.items() if deps.isdisjoint(waiting)), None)
        if ready is None:
            raise BackendError("cyclic theorem layer imports")
        stacked.append(ready)
        del waiting[ready]
    return list(reversed(stacked))


def _join(envelope, theorem_paths, main_crate):
    """Reconstruct the ordered MIR projection from the CLI's theorem inputs.

    The caller must supply the complete theorem list in verdict argument order.
    Every selected Named byte span, including its packed payload, must match.
    No source theorem or compiler semantics are inferred from byte equality.
    """
    proofs = [theorem_layers(path) for path in theorem_paths]
    if not proofs or len({p["compiler"] for p in proofs}) != 1:
        raise BackendError("missing or inconsistent theorem compiler identities")
    layers = []
    for index, proof in enumerate(proofs):
        for layer in proof["layers"]:
            if layer["lower"] is None and layer["type_depth"] > envelope["max_type_depth"]:
                raise BackendError("theorem needs a larger MIR type depth")
            layers.append({**layer, "input": index})
    if len(layers) != len(envelope["crates"]):
        raise BackendError("MIR and theorem layer counts differ")
    order = _verdict_order(layers)
    joined = []
    for position, source in enumerate(order):
        layer = layers[source]
        for kind, records in layer["owners"].items():
            actual = envelope["crates"][position][kind + "s"]
            if [(item["id"], item["named_sha256"]) for item in actual] != records:
                raise BackendError(f"theorem {kind} bytes differ in MIR crate {position}")
        joined.append({key: layer[key] for key in ("input", "crate", "lower", "sliced", "offset", "size", "unit_sha256", "boundaries")})
    entry = envelope["entry"]
    function = envelope["crates"][entry["crate"]]["functions"][entry["index"]]
    # base/src/item.rt applies ItemId::child twice, including each separator.
    identifier = 0xCBF29CE484222325
    for byte in main_crate.encode() + b"\xffmain\xff":
        identifier = ((identifier ^ byte) * 0x100000001B3) % (1 << 64)
    if (identifier != envelope["main"] or joined[entry["crate"]]["crate"] != main_crate
            or function["name"] != main_crate + "::main"):
        raise BackendError("MIR main belongs to another theorem or function")
    return {"outcome": "unproved", "mir_sha256": envelope["sha256"], "main": envelope["main"],
            "theorems": [{k: v for k, v in proof.items() if k != "layers"} for proof in proofs],
            "ordered_layers": joined,
            "scope": "structural layer correspondence; opaque bodies, external interfaces, logic and Program.theorem equality unchecked"}


def match_theorem_layers(mir, theorem_paths, *, main_crate):
    """Compare a MIR file to the supplied complete ordered verdict inputs."""
    return _join(mir_envelope(mir), theorem_paths, main_crate)


def verdict_mir(mir, execution_root, action):
    """Use the exact theorem argument suffix of the retained Bazel action."""
    args = action["arguments"]
    if (args.count("--crate-name") != 1 or any(arg.startswith("--crate-name=") for arg in args)
            or args.index("--crate-name") + 1 == len(args)):
        raise BackendError("missing or ambiguous verdict crate name")
    crate = args[args.index("--crate-name") + 1]
    if not isinstance(crate, str) or not crate or crate.startswith("-"):
        raise BackendError("invalid verdict crate name")
    if any(arg.endswith(".typing") for arg in args) or any(name.endswith(".typing") for name in action["inputs"]):
        raise BackendError("verdict MIR expects complete theorem inputs, not typing inputs")
    names = [arg for arg in args if arg.endswith(".theorem")]
    if (not names or len(names) != len(set(names)) or names != args[-len(names):]
            or set(names) != {name for name in action["inputs"] if name.endswith(".theorem")}):
        raise BackendError("theorem arguments do not match verdict inputs")
    envelope = mir_envelope(mir)
    paths = [Path(execution_root) / name for name in names]
    return {**envelope, "layer_match": _join(envelope, paths, crate)}
