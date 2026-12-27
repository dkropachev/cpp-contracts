"""Independent reifications of typed Rust source and drop-elaborated MIR."""

import re

from .exits import arithmetic, literal, operation, word
from .extract import extract_rust_shared_input

STAGE = "mir_drops_elaborated_and_const_checked"
BOX = "std::boxed::Box<u8>"
BOX_PAIR = f"({BOX}, {BOX})"
BUFFER = "&mut (&mut [u8], usize)"
SLICE = "&[u8]"
FAT = (SLICE, "&mut [u8]", "*const [u8]")
# Second halves of scalar result and argument slots. The supported
# two-argument signatures cannot store a pair in any of them.
CAPACITY, BYTE, INDEX = 2, 4, 6
NEW = ("alloc", "std::boxed::Box::<T>::new")
UNWRAP = ("core", "std::option::Option::<T>::unwrap")
ARITHMETIC = {"Add": "add", "Sub": "subtract", "Mul": "multiply"}
COMPARISONS = {"==": "Eq", "!=": "Ne", "<": "Lt", "<=": "Le", ">": "Gt", ">=": "Ge"}


def _slot(local):
    # Zero is reserved for the one borrowed cell. A pair also uses slot+1.
    return local * 2 + 1


def _read(local):
    return ("parameter", _slot(local))


def _provider(node):
    return node["crate"], node["callee"]


def _number(node):
    if not node.get("internal", True) and node["crate"] == "core":
        match = re.fullmatch(r"core::num::<impl (\w+)>::(checked|wrapping)_(add|sub|mul)", node["callee"])
        if match:
            return match.groups()
    raise ValueError(f"unsupported call {node.get('callee')}")


def _cast(src, dest, value, width):
    a, b = (word(t, width)["bits"] for t in (src, dest))
    if src.startswith("i") and a < b:
        return ("extend", 1 << a, 1 << b, value)
    return ("convert", 1 << b, value) if a != b else value


def _compare(op, ty, args, width):
    if op not in COMPARISONS.values():
        raise ValueError(f"unsupported comparison {op}")
    return operation(ty, op, args, word(ty, width)["bits"], [])


class _Tree:
    def __init__(self, units, name, config, leaf=False):
        self.units = units
        self.name = name
        self.config = config
        self.width = config["pointer_width"]
        self.leaf = leaf
        self.unit = units[name]
        self.input = self.unit["source_receipt"]["preservation"]
        self.borrow = None
        self.buffer = self.slice = None
        self.entry = []
        self.library = set()

    def parameters(self, args):
        for local, ty in args:
            if ty in (BUFFER, SLICE):
                if self.leaf or self.entry:
                    raise ValueError("expected one leading byte slice or buffer")
                if ty == BUFFER:
                    self.buffer = local
                    self.entry.extend([CAPACITY, 0, BYTE])
                else:
                    self.slice = local
                    self.entry.extend([CAPACITY, BYTE])
            elif ty.startswith("&mut "):
                if self.borrow is not None or self.leaf:
                    raise ValueError("expected at most one exclusive scalar input and no borrowed leaf inputs")
                self.borrow = local
                self.entry.append(0)
            else:
                self.entry.append(_slot(local))

    def initialize(self, body):
        if self.buffer is not None or self.slice is not None:
            index = 0 if self.buffer is not None else self.entry[-1]
            return ("assign", INDEX, ("parameter", index), body)
        return body

    def invoke(self, node, arg, dest, next_):
        name = "::".join(_provider(node))
        if self.leaf or name == self.name or name not in self.units:
            raise ValueError(f"expected a selected non-recursive scalar leaf for {name}")
        unit = self.units[name]
        if unit["source_receipt"]["def_hash"] != node["def_hash"]:
            raise ValueError("selected local callee identity mismatch")
        if any(c["op"] != "literal" or c["value"] is not True for c in unit["contract"]["requires"]):
            raise ValueError(f"local leaf {name} needs a separate call-site precondition rule")
        child = type(self)(self.units, name, self.config, leaf=True)
        body = child.program()
        slot, = child.entry
        self.library.update(child.library)
        key = sorted(self.units).index(name)
        return ("invoke", key, slot, arg, dest, body, next_)

    def observe(self, node):
        self.library.add((*_provider(node), node["def_hash"]))


class _Source(_Tree):
    """Source control is lexical. Only top-level bindings may own boxes."""

    def field(self, x, i):
        return (self.buffer is not None and x.get("field") == i
                and x["base"]["deref"]["local"] == self.buffer)

    def data(self, x):
        return (self.slice is not None and x.get("local") == self.slice) or self.field(x, 0)

    def pure(self, x):
        ty = x["type"]
        scalar = word(ty, self.width)
        if "literal" in x:
            value = int(x["literal"])
            if not 0 <= value < 1 << (scalar["bits"] - int(scalar["signed"])):
                raise ValueError("out-of-range Rust literal")
            return literal(value)
        if "local" in x:
            return _read(x["local"])
        if self.field(x, 1):
            return ("parameter", 0)
        if "length" in x and self.data(x["length"]):
            return ("parameter", CAPACITY)
        if "deref" in x and self.borrow is not None and x["deref"]["local"] == self.borrow:
            return ("parameter", 0)
        if "temporary" in x:
            return self.pure(x["temporary"])
        if "cast" in x:
            return _cast(x["cast"]["type"], ty, self.pure(x["cast"]), self.width)
        if x.get("binary") in COMPARISONS:
            left, right = x["left"], x["right"]
            return _compare(COMPARISONS[x["binary"]], left["type"],
                            [self.pure(left), self.pure(right)], self.width)
        raise ValueError(f"{self.name}: unsupported source operand")

    def panic(self):
        return ("sourceExit", 1, literal(0)) if self.config["unwinds"] else "panicAbort"

    def value(self, x, dest, next_):
        def save(value):
            if dest is None:
                return ("sourceExit", 0, value)
            return ("write", value, next_) if dest == 0 else ("assign", dest, value, next_)

        if "slice" in x and self.data(x["slice"]):
            index = self.pure(x["index"])
            return ("choose", ("less", index, ("parameter", CAPACITY)),
                    ("fetch", index, 1, save(("parameter", 1))), self.panic())
        if x.get("binary") in ("+", "-", "*"):
            op = {"+": "add", "-": "subtract", "*": "multiply"}[x["binary"]]
            ty = x["type"]
            result, fits = arithmetic(op, ty, self.pure(x["left"]), self.pure(x["right"]),
                                      word(ty, self.width)["bits"])
            return ("choose", fits, save(result), self.panic()) if self.config["overflow_checks"] else save(result)
        if "callee" not in x:
            return save(self.pure(x))
        if x["internal"]:
            arg, = x["args"]
            # Slot 1 is a temporary, disjoint from all HIR bindings.
            return self.invoke(x, self.pure(arg), 1, save(("parameter", 1)))
        self.observe(x)
        unwrap = _provider(x) == UNWRAP
        if unwrap:
            x, = x["args"]
            self.observe(x)
        ty, policy, op = _number(x)
        if unwrap != (policy == "checked"):
            raise ValueError("checked arithmetic must feed Option::unwrap")
        a, b = map(self.pure, x["args"])
        result, fits = arithmetic(ARITHMETIC[op.title()], ty, a, b, word(ty, self.width)["bits"])
        return ("choose", fits, save(result), self.panic()) if unwrap else save(result)

    def allocation(self, call, slot, following):
        if self.leaf or call["type"] != BOX or call.get("internal", True) or _provider(call) != NEW:
            raise ValueError("expected an owned Box<u8> from alloc")
        self.observe(call)
        arg, = call["args"]
        return ("allocate", slot, self.pure(arg), following)

    def block(self, block, after=None, *, outer=False):
        if "statements" not in block:
            raise ValueError("expected a source block")
        following = after
        tail = block["tail"]
        if tail is not None:
            if "if" in tail:
                if after is not None or not tail["else"]:
                    raise ValueError("expected terminal if with both branches")
                following = ("choose", self.pure(tail["if"]), self.block(tail["then"]), self.block(tail["else"]))
            elif "return" in tail:
                following = self.value(tail["return"], None, None)
            else:
                if after is not None:
                    raise ValueError("unsupported non-terminal source expression")
                following = self.value(tail, None, None)
        # With an immediate partial move the moved field is the newest
        # binding. The one remaining field is dropped with the tuple.
        pending = None
        for stmt in reversed(block["statements"]):
            if pending is not None:
                local, field, dest = pending
                if stmt["let"]["local"] != local or stmt["init"]["type"] != BOX_PAIR:
                    raise ValueError("expected an immediately preceding pair of boxes")
                left, right = stmt["init"]["tuple"]
                slot = _slot(local)
                following = ("relocate", slot + field, dest, following)
                following = self.allocation(left, slot, self.allocation(right, slot + 1, following))
                pending = None
                continue
            if "return" in stmt:
                following = self.value(stmt["return"], None, None)
            elif following is None:
                raise ValueError("missing scalar return")
            elif "if" in stmt and stmt["else"] is None:
                following = ("choose", self.pure(stmt["if"]), self.block(stmt["then"], following), following)
            elif "let" in stmt:
                x = stmt["init"]
                slot = _slot(stmt["let"]["local"])
                if x["type"] == BOX:
                    if self.leaf or not outer:
                        raise ValueError("expected a scope-local Box<u8>")
                    if x.get("field") in (0, 1) and x["base"]["type"] == BOX_PAIR:
                        pending = (x["base"]["local"], x["field"], slot)
                    else:
                        following = self.allocation(x, slot, following)
                else:
                    word(x["type"], self.width)
                    following = self.value(x, slot, following)
            elif "assign" in stmt and self.borrow is not None and stmt["assign"]["deref"]["local"] == self.borrow:
                following = self.value(stmt["value"], 0, following)
            elif "assign" in stmt and self.field(stmt["assign"], 1):
                following = self.value(stmt["value"], 0, following)
            elif ("assign" in stmt and self.buffer is not None
                  and self.field(stmt["assign"]["slice"], 0)):
                index = self.pure(stmt["assign"]["index"])
                following = ("choose", ("less", index, ("parameter", CAPACITY)),
                             ("deposit", index, self.pure(stmt["value"]), following), self.panic())
            else:
                raise ValueError("unsupported source statement")
        if pending is not None or following is None:
            raise ValueError("expected a scalar return and complete owner initialization")
        return following

    def program(self):
        source = self.input["source"]
        self.parameters((p["binding"]["local"], p["type"]) for p in source["parameters"])
        return self.initialize(self.block(source["body"], outer=True))


class _Mir(_Tree):
    """Expand the acyclic CFG without resolving any condition or substituting values."""

    stage = "mir"

    def slice_place(self, p, live):
        local, = p
        return (local in live and self.types[local] in FAT and
                (local == self.slice or ("data", local) in live))

    def indexed(self, place, live):
        local, deref, index = place
        if deref != "*" or not self.slice_place([local], live) or self.types[local] == "*const [u8]":
            raise ValueError("unknown byte provenance")
        return self.operand({"copy": [index["index"]]}, live)

    def owner(self, place):
        local, *path = place
        if not path and self.types[local] == BOX:
            return _slot(local)
        if path in ([0], [1]) and self.types[local] == BOX_PAIR:
            return _slot(local) + path[0]
        raise ValueError("unsupported box owner place")

    def operand(self, x, live):
        if type(x) is bool:
            return literal(int(x))
        if "bits" in x:
            return literal(x["bits"])
        (kind, value), = x.items()
        if kind in ("u8", "u32", "u64", "usize"):
            return literal(value)
        if kind not in ("copy", "move"):
            raise ValueError("unsupported MIR operand")
        local, *projection = value
        if local not in live:
            raise ValueError("uninitialized MIR read")
        if local == self.borrow and projection == ["*"]:
            return ("parameter", 0)
        if local == self.buffer and projection == ["*", 1]:
            return ("parameter", 0)
        if projection == ["Some", 0] and (local, "Some") in live:
            return _read(local)
        if projection in ([0], [1]) and self.types[local].endswith(", bool)"):
            return ("parameter", _slot(local) + projection[0])
        if projection:
            raise ValueError("unsupported MIR projection")
        word(self.types[local], self.width)
        return _read(local)

    def statement(self, stmt, live):
        if "clear" in stmt:
            live.discard(stmt["clear"])
            live.discard(("data", stmt["clear"]))
            live.discard((stmt["clear"], "Some"))
            ty = self.types[stmt["clear"]]
            if ty in (BOX, BOX_PAIR):
                return ("vacant", _slot(stmt["clear"]), int(ty == BOX_PAIR))
            return None
        dest, *path = stmt["dest"]
        x = stmt["value"]
        if self.buffer is not None or self.slice is not None:
            if not path and self.types[dest] in FAT:
                if self.types[dest] == "&mut [u8]":
                    if self.buffer is None or x != {"copy": [self.buffer, "*", 0]}:
                        raise ValueError("unexpected mutable data pointer")
                else:
                    kind = "ref" if self.types[dest] == SLICE else "metadata"
                    local, deref = x[kind]
                    if deref != "*" or not self.slice_place([local], live):
                        raise ValueError("unknown slice reborrow")
                live.update([dest, ("data", dest)])
                return None
            if not path and isinstance(x, dict) and x.get("operation") == "PtrMetadata":
                arg, = x["args"]
                if not self.slice_place(arg.get("copy", arg.get("move")), live):
                    raise ValueError("unknown slice metadata")
                live.add(dest)
                return ("assign", _slot(dest), ("parameter", CAPACITY))
            if path and self.types[dest] == "&mut [u8]":
                return ("deposit", self.indexed(stmt["dest"], live), self.operand(x, live))
            elif not path and isinstance(x, dict) and len(x.get("copy", [])) == 3 and isinstance(x["copy"][-1], dict):
                index = self.indexed(x["copy"], live)
                live.add(dest)
                return ("fetch", index, _slot(dest))
        if x == "unit":
            if path or self.types[dest] != "()":
                raise ValueError("unexpected unit assignment")
            return None
        if not path and self.types[dest] == BOX_PAIR:
            left, right = x["tuple"]
            return ("pack", self.owner(left["move"]), self.owner(right["move"]), _slot(dest))
        if not path and self.types[dest] == BOX:
            return ("relocate", self.owner(x["move"]), _slot(dest))
        if not path and isinstance(x, dict) and x.get("variant") == "Some":
            if x["type"] != "std::option::Option" or self.types[dest] != "std::option::Option<u8>":
                raise ValueError("unsupported optimized Option representation")
            arg, = x["fields"]
            value = self.operand(arg, live)
            live.update((dest, (dest, "Some")))
            return ("pair", _slot(dest), value, literal(1))
        if not path:
            live.discard((dest, "Some"))
        pair = None
        if isinstance(x, dict) and "operation" in x:
            op, ty = x["operation"], x["type"]
            args = [self.operand(a, live) for a in x["args"]]
            base = op.removesuffix("WithOverflow").removesuffix("Unchecked")
            if base in ARITHMETIC:
                value, fits = arithmetic(ARITHMETIC[base], ty, *args, word(ty, self.width)["bits"])
                if op == base + "Unchecked":
                    if path:
                        raise ValueError("unsupported unchecked arithmetic destination")
                    live.add(dest)
                    return ("guarded", fits, _slot(dest), value)
                if base != op:
                    pair = ("negate", fits)
            else:
                value = _compare(op, ty, args, self.width)
        elif isinstance(x, dict) and "cast" in x:
            src, dst = x["cast"].split(" as ")
            value = _cast(src, dst, self.operand(x["operand"], live), self.width)
        else:
            value = self.operand(x, live)
        if path:
            if pair or not ((dest == self.borrow and path == ["*"]) or
                            (dest == self.buffer and path == ["*", 1])):
                raise ValueError("unsupported MIR write")
            return ("write", value)
        live.add(dest)
        return ("pair", _slot(dest), value, pair) if pair else ("assign", _slot(dest), value)

    def walk(self, bb, prefix, live):
        self.budget -= 1
        if self.budget < 0 or bb in prefix:
            raise ValueError("cyclic MIR or path budget exceeded")
        live = set(live)
        if type(bb) is not int or not 0 <= bb < len(self.blocks):
            raise ValueError("missing MIR block")
        block = self.blocks[bb]
        statements = [self.statement(stmt, live) for stmt in block["statements"]]

        def follow(target):
            return self.walk(target, (*prefix, bb), live)

        def panic():
            if not self.config["unwinds"] or block["on_panic"] == "abort":
                return "panicAbort"
            target = block["on_panic"]
            if target == "resume":
                return ("mirExit", 1, literal(0))
            if type(target) is int and self.blocks[target]["cleanup"]:
                return follow(target)
            raise ValueError("unsupported panic edge")

        kind = block["kind"]
        if kind == "return" and 0 in live:
            node = ("mirExit", 0, _read(0))
        elif kind == "unwind" and block["cleanup"]:
            node = ("mirExit", 1, literal(0))
        elif kind == "goto":
            target, = block["successors"]
            node = follow(target)
        elif kind == "switch" and block["boolean"]:
            cases = {a["value"]: a["target"] for a in block["cases"]}
            node = ("choose", self.operand(block["discr"], live),
                    *(follow(cases.get(i, block["otherwise"])) for i in (1, 0)))
        elif kind == "switch" and "integer" in block:
            width = block["integer"]["width"]
            if width != word(block["integer"]["type"], self.width)["bits"]:
                raise ValueError("invalid switch width")
            discr = self.operand(block["discr"], live)
            node = follow(block["otherwise"])
            for case in reversed(block["cases"]):
                if not 0 <= case["value"] < 1 << width:
                    raise ValueError("switch value out of range")
                node = ("choose", ("equal", discr, literal(case["value"])), follow(case["target"]), node)
        elif kind == "unreachable":
            node = "invalid"
        elif kind == "assert":
            test = self.operand(block["condition"], live)
            node = ("choose", test if block["expected"] else ("negate", test),
                    follow(block["normal"]), panic())
        elif kind == "drop" and block["drop_type"] == BOX:
            node = ("destroy", self.owner(block["place"]), follow(block["normal"]))
        elif kind == "call":
            dest = block["dest"]
            live.discard((dest, "Some"))
            slot = _slot(dest)
            args = block["args"]
            if not block["internal"]:
                self.observe(block)
            if not block["internal"] and _provider(block) == ("core", "std::intrinsics::cold_path") and not args:
                node = follow(block["normal"])
            elif not block["internal"] and _provider(block) == ("core", "core::slice::<impl [T]>::len"):
                data, = args
                if not self.slice_place(data["move"], live):
                    raise ValueError("slice length of unrelated storage")
                live.add(dest)
                node = ("assign", slot, ("parameter", CAPACITY), follow(block["normal"]))
            elif (not block["internal"] and _provider(block) == ("core", "std::option::unwrap_failed")
                  and not args and block["normal"] is None):
                node = panic()
            elif not block["internal"] and _provider(block) == UNWRAP:
                arg, = args
                local, = arg["move"]
                if local not in live or self.types[local] != f"std::option::Option<{self.types[dest]}>":
                    raise ValueError("expected a checked Option operand")
                failure = panic()
                live.add(dest)
                node = ("choose", ("parameter", _slot(local) + 1),
                        ("assign", slot, _read(local), follow(block["normal"])), failure)
            else:
                values = [self.operand(a, live) for a in args]
                live.add(dest)
                next_ = follow(block["normal"])
                if block["internal"]:
                    arg, = values
                    node = self.invoke(block, arg, slot, next_)
                elif _provider(block) == NEW and not self.leaf and self.types[dest] == BOX:
                    arg, = values
                    node = ("allocate", slot, arg, next_)
                else:
                    ty, policy, op = _number(block)
                    result, fits = arithmetic(ARITHMETIC[op.title()], ty, *values, word(ty, self.width)["bits"])
                    node = (("pair", slot, result, fits, next_) if policy == "checked"
                            else ("assign", slot, result, next_))
        else:
            raise ValueError(f"unsupported MIR terminator {kind}")
        for stmt in reversed(statements):
            if stmt is None:
                continue
            if stmt[0] == "pack":
                _, left, right, dst = stmt
                node = ("relocate", left, dst, ("relocate", right, dst + 1, node))
            elif stmt[0] == "guarded":
                _, fits, dst, value = stmt
                node = ("choose", fits, ("assign", dst, value, node), "invalid")
            else:
                node = (*stmt, node)
        return node

    def program(self):
        graph = self.input[self.stage]
        self.blocks = graph["blocks"]
        self.types = graph["types"]
        self.budget = 4096
        args = range(1, graph["arguments"] + 1)
        self.parameters((i, self.types[i]) for i in args)
        return self.initialize(self.walk(0, (), args))


def _validate(unit, config, witness):
    receipt = unit["source_receipt"]
    pair = receipt.get("preservation") or {}
    if not pair.get("text") or not pair.get("source") or not pair.get("mir") or receipt["mir_stage"] != STAGE:
        raise ValueError(f"{unit['qualified_name']}: unsupported source or MIR at {STAGE}")
    graph = pair["mir"]
    if graph["unwinds"] != config["unwinds"]:
        raise ValueError("panic strategy mismatch")
    args = pair["source"]["parameters"]
    if [a["type"] for a in args] != graph["types"][1:graph["arguments"]+1]:
        raise ValueError("source and MIR signatures differ")
    width = config["pointer_width"]
    if unit["result_type"] != word(graph["types"][0], width):
        raise ValueError("expected a scalar result")
    names = [a["binding"]["name"] for a in args]
    types = [a["type"] for a in args]
    memory = None
    if types and types[0] in (SLICE, BUFFER):
        if width != 64 or types not in ([SLICE, "usize"], [BUFFER, "u8"]):
            raise ValueError("unsupported byte slice signature")
        memory = "buffer" if types[0] == BUFFER else "slice"
        fields = ("cap", "len", "byte") if memory == "buffer" else ("len", "byte")
        names = [*(names[0] + "." + field for field in fields), names[1]]
        types = ["usize"] * (len(fields)-1) + ["u8", types[1]]
    if len(set(names)) != len(names) or "result" in names or names != [p["name"] for p in unit["parameters"]]:
        raise ValueError("ambiguous scalar parameter binding")
    limits, writes = [], []
    for i, (ty, p) in enumerate(zip(types, unit["parameters"], strict=True)):
        if ty.startswith("&mut ") or (memory == "buffer" and i < 3):
            writes.append({"op": "exclusive-input", "name": p["name"]})
        if p["type"] != word(ty.removeprefix("&mut "), width):
            raise ValueError("unexpected scalar parameter type")
        limits.append(1 << p["type"]["bits"])
    if memory:
        limits[0] = 1 << 63  # Rust slice allocation size cannot exceed isize::MAX.
    contract = unit["contract"]
    if (contract["status"] != "ready" or contract["models"]
            or contract["modifies"] != (writes or [{"op": "empty-footprint"}])):
        raise ValueError("expected a ready inline scalar contract with exact footprint")
    if witness is None:
        witness = [0] * len(limits)
    if (type(witness) is not list or len(witness) != len(limits)
            or any(type(n) is not int or not 0 <= n < limit for n, limit in zip(witness, limits))):
        raise ValueError("witness must contain one bit pattern per input")
    return dict(witness=witness, limits=limits, names=names, writes=writes, memory=memory)


def derive_preservation(manifest_path, *, package, roots, witnesses=None, profile="dev",
                        panic="unwind", target_dir=None, features=(), no_default_features=False, codegen=False,
                        llvm=False, machine=False, inline_sites=None, archive_log=None):
    """Select contracted monomorphic roots, including every local leaf."""
    if not isinstance(roots, (list, tuple)) or not roots or any(type(x) is not str or not x for x in roots):
        raise ValueError("expected qualified preservation roots")
    if witnesses is None:
        witnesses = {}
    if type(witnesses) is not dict or set(witnesses) - set(roots) or len(set(roots)) != len(roots):
        raise ValueError("unexpected witness or duplicate preservation root")
    bundle = extract_rust_shared_input(
        manifest_path, package=package, profile=profile, target_dir=target_dir, panic=panic,
        features=features, no_default_features=no_default_features, preservation_roots=roots, codegen=codegen, llvm=llvm,
        machine=machine, archive_log=archive_log,
    )
    selected, = bundle["profiles"]
    config = {**selected["configuration"], "unwinds": panic == "unwind"}
    units = {}
    claims = {}
    for name in sorted(roots):
        matches = [u for u in selected["units"] if u["qualified_name"] == name]
        if len(matches) != 1:
            raise ValueError(f"missing or ambiguous contracted instance {name}")
        unit, = matches
        units[name] = unit
        claims[name] = _validate(unit, config, witnesses.get(name))
    for name, unit in units.items():
        source, mir = _Source(units, name, config), _Mir(units, name, config)
        receipt = unit["source_receipt"]
        claims[name].update(
            source=source.program(), mir=mir.program(), source_entry=source.entry, mir_entry=mir.entry,
            library=sorted(source.library | mir.library), contract=unit["contract"],
            instance=unit["target_id"], def_hash=receipt["def_hash"], location=unit["source"],
            inputs=unit["freshness"], trees=receipt["preservation"],
            contract_metadata=receipt["contract_metadata_sha256"],
        )
    spec = {"profile": config, "stage": STAGE, "compiler": bundle["frontend"],
            "toolchain": bundle["toolchain"], "input": selected["input_fingerprint"], "claims": claims}
    if codegen:
        from .lowering import add_codegen
        add_codegen(spec, units)
    if llvm:
        from .llvm import add_llvm
        add_llvm(spec)
    if machine:
        from .machine import add_machine
        add_machine(spec, inline_sites)
    return spec
