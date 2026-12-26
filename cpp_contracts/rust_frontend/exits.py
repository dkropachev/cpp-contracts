"""Recover expressions, allocation decisions and explicit cleanup from Rust MIR."""

import re
from dataclasses import dataclass

from .contracts import BOOL, INT_SUFFIX_TYPES, parse_rust_contract_expr
from .extract import extract_rust_shared_input


def word(name, pointer_width):
    if name == "bool":
        return BOOL
    if name in ("usize", "isize"):
        return {"kind": "integer", "bits": pointer_width, "signed": name == "isize", "source_type": name}
    return INT_SUFFIX_TYPES[name]


def literal(value):
    return ("literal", value)


def arithmetic(op, name, x, y, width):
    """Pair the exact bit-pattern result with its representability condition."""
    m = 1 << width
    result = (op, m, x, y)
    if name.startswith("i"):
        fits = (f"signed_{op[:3]}_ok", m, x, y)
    elif op == "subtract":
        fits = ("less_equal", y, x)
    else:
        fits = ("fits_" + op[:3], m, x, y)
    return result, fits


def operation(name, op, args, bits, guards):
    x = args[0]
    m = 1 << bits
    signed = name.startswith("i")
    if op == "Not":
        return ("xor_bits", x, literal(m - 1))
    if op == "Neg":
        guards.append(("negate", ("equal", x, literal(m // 2))))
        return ("subtract", m, literal(0), x)
    x, y = args
    if op in ("Eq", "Ne"):
        eq = ("equal", x, y)
        return eq if op == "Eq" else ("negate", eq)
    if op in ("Lt", "Le", "Gt", "Ge"):
        if signed:
            x, y = [("xor_bits", a, literal(m // 2)) for a in (x, y)]
        if op in ("Gt", "Ge"):
            x, y = y, x
        return ("less" if op in ("Lt", "Gt") else "less_equal", x, y)
    if op in ("Div", "Rem"):
        guards.append(("nonzero", y))
        if signed:
            guards.append(("negate", ("both", ("equal", x, literal(m // 2)),
                                       ("equal", y, literal(m - 1)))))
            return ("signed_" + op.lower(), m, x, y)
        return ("divide" if op == "Div" else "modulo", x, y)
    if op in ("Shl", "Shr"):
        guards.append(("less", y, literal(bits)))
        return ("shift_left" if op == "Shl" else "arithmetic_right" if signed else "shift_right", bits, x, y)
    if op.startswith("Bit"):
        return ({"BitXor": "xor_bits", "BitOr": "union_bits", "BitAnd": "mask"}[op], x, y)
    kind = {"Add": "add", "Mul": "multiply", "Sub": "subtract"}[op.removesuffix("WithOverflow")]
    value, fits = arithmetic(kind, name, x, y, bits)
    if op.endswith("WithOverflow"):
        return ("pair", value, ("negate", fits))
    # Plain release arithmetic can silently wrap. Absence of an Assert is
    # insufficient for an exact arithmetic contract.
    guards.append(fits)
    return value


def number_method(match, args, bits):
    name, policy, op = match.groups()
    kind = {"add": "add", "sub": "subtract", "mul": "multiply"}[op]
    x, y = args
    value, fits = arithmetic(kind, name, x, y, bits)
    if policy == "checked":
        return ("option", fits, value)
    if policy == "wrapping":
        return value
    if name.startswith("i"):
        half = 1 << (bits - 1)
        positive = ("less", x, literal(half))
        if op == "mul":
            positive = ("equal", positive, ("less", y, literal(half)))
        limit = ("select", positive, literal(half - 1), literal(half))
    else:
        limit = literal(0 if op == "sub" else (1 << bits) - 1)
    return ("select", fits, value, limit)


@dataclass(frozen=True)
class Owner:
    site: int
    sequence: bool


class Paths:
    """Symbolic execution keeps both successors, including failed assertions."""

    def __init__(self, graph, width):
        self.blocks = graph["blocks"]
        self.types = graph["types"]
        self.unwinds = graph["unwinds"]
        self.width = width
        self.inputs = {f"arg{i}": word(self.types[i], width) for i in range(1, graph["arguments"] + 1)}
        self.allocations = {}
        self.budget = 4096
        self.summaries = {}

    def read(self, expr, env, guards):
        def read(e):
            return self.read(e, env, guards)

        if expr in ("unit", "string-literal"):
            return expr
        if type(expr) is bool:
            return literal(int(expr))
        if "operation" in expr:
            args = [read(a) for a in expr["args"]]
            ty = expr["type"]
            return operation(ty, expr["operation"], args, word(ty, self.width)["bits"], guards)
        if "cast" in expr:
            src, dst = expr["cast"].split(" as ")
            a, b = [word(t, self.width)["bits"] for t in (src, dst)]
            value = read(expr["operand"])
            if src.startswith("i") and a < b:
                return ("extend", 1 << a, 1 << b, value)
            return value if a == b else ("convert", 1 << b, value)
        if "bits" in expr:
            return literal(expr["bits"])
        if "variant" in expr and expr["type"] == "std::result::Result":
            value, = expr["fields"]
            return ("result", {"Ok": 0, "Err": 1}[expr["variant"]], read(value))
        (kind, data), = expr.items()
        if kind == "array":
            return ("array", [read(e) for e in data])
        if kind in ("u8", "u32", "u64", "usize"):
            return literal(data)
        if kind not in ("move", "copy", "mut", "ref"):
            raise ValueError("unsupported operand " + kind)
        local, *fields = data
        value = env[local]
        if fields:
            field, = fields
            if value[0] == "pair" and field in (0, 1):
                return value[1 + field]
            if value[0] == "array" and isinstance(field, dict):
                index, items = env[field["index"]], value[1]
                guards.append(("less", index, literal(len(items))))
                output = literal(0)
                for i in reversed(range(len(items))):
                    output = ("select", ("equal", index, literal(i)), items[i], output)
                return output
            raise ValueError("unsupported projection")
        if kind in ("mut", "ref"):
            return ("borrow", value)
        if isinstance(value, Owner):
            if kind != "move":
                raise ValueError("copy of owner")
            del env[local]
        return value

    def panic(self, block, env, prefix):
        if not self.unwinds:
            return "abort"
        target = block["on_panic"]
        if target == "resume":
            return ("finish", 2, literal(0))
        if target == "abort":
            return "abort"
        if type(target) is int and self.blocks[target]["cleanup"]:
            return self.walk(target, env, prefix)
        raise ValueError("panic without a modeled cleanup edge")

    def call(self, block, env, prefix, guards):
        callee = (block["crate"], block["callee"])
        args = [self.read(a, env, guards) for a in block["args"]]
        dest = block["dest"]
        name = self.types[dest]
        site = block["block"]
        self.summaries[site] = {"provider": block["crate"], "callee": block["callee"],
                                "definition": block["def_hash"]}

        def next_with(value):
            return self.walk(block["normal"], {**env, dest: value}, prefix)

        if callee == ("core", "core::panicking::panic"):
            return self.panic(block, env, prefix)
        if callee == ("core", "std::mem::forget") and isinstance(args[0], Owner):
            # The forgotten token remains outstanding, even after StorageDead.
            return next_with("unit")
        if callee == ("core", "std::option::Option::<T>::unwrap") and args[0][0] == "option":
            _, fits, value = args[0]
            return ("decide", fits, next_with(value), self.panic(block, env, prefix))
        if callee == ("core", "std::result::Result::<T, E>::is_err"):
            (borrow, (tag, failed)), = args
            if borrow == "borrow" and tag == "reservation":
                return next_with(failed)
        if callee[0] == "core":
            match = re.fullmatch(r"core::num::<impl (\w+)>::(checked|wrapping|saturating)_(add|sub|mul)", callee[1])
            if match:
                return next_with(number_method(match, args, word(match[1], self.width)["bits"]))
        if callee == ("alloc", "std::vec::Vec::<T>::new") and name == "std::vec::Vec<u8>":
            owner = Owner(site, True)
            env[owner] = literal(0)
            return ("acquire", site, 0, next_with(owner))
        if callee == ("alloc", "std::vec::Vec::<T, A>::push"):
            (borrow, owner), _ = args
            if borrow == "borrow" and isinstance(owner, Owner) and owner.sequence:
                if env[owner] == literal(0):
                    raise ValueError("push without a reservation requires a growth model")
                # The kernel checks the capacity floor on the selected path.
                return ("store", owner.site, env[owner], next_with("unit"))
        if callee in {("alloc", "std::vec::Vec::<T, A>::try_reserve_exact"),
                      ("alloc", "std::boxed::Box::<T>::new")}:
            # One independent allocation choice per compiler site.
            if site not in self.allocations:
                self.allocations[site] = len(self.inputs) + len(self.allocations)
            failed = ("parameter", self.allocations[site])
            if name == "std::boxed::Box<u8>":
                return ("decide", failed, "abort", ("acquire", site, 1, next_with(Owner(site, False))))
            (borrow, owner), length = args
            if borrow == "borrow" and isinstance(owner, Owner) and owner.sequence:
                if env[owner] != literal(0):
                    raise ValueError("expected reservation on a fresh vector")
                impossible = ("less_equal", literal(1 << (self.width - 1)), length)
                error = ("either", impossible, ("both", ("nonzero", length), failed))
                env[owner] = ("select", error, literal(0), length)
                return next_with(("reservation", error))
        raise ValueError(f"unsupported call {callee}")

    def walk(self, bb, env, prefix):
        self.budget -= 1
        if bb in prefix or self.budget < 0:
            raise ValueError("loop or exit path budget exceeded")
        block = self.blocks[bb]
        prefix = (*prefix, bb)
        env = env.copy()
        guards = []
        for stmt in block["statements"]:
            if "clear" in stmt:
                env.pop(stmt["clear"], None)
            else:
                local, = stmt["dest"]
                env[local] = self.read(stmt["value"], env, guards)
        kind = block["kind"]

        def follow(target):
            return self.walk(target, env, prefix)

        if kind == "return":
            result = env[0]
            if result[0] == "result":
                node = ("finish", result[1], result[2])
            else:
                node = ("finish", 0, result)
        elif kind == "unwind":
            node = ("finish", 2, literal(0))
        elif kind == "goto":
            target, = block["successors"]
            node = follow(target)
        elif kind == "switch" and block["boolean"]:
            test = self.read(block["discr"], env, guards)
            cases = {c["value"]: c["target"] for c in block["cases"]}
            node = ("decide", test, *(follow(cases.get(i, block["otherwise"])) for i in (1, 0)))
        elif kind == "assert":
            test = self.read(block["condition"], env, guards)
            node = ("decide", test if block["expected"] else ("negate", test),
                    follow(block["normal"]), self.panic(block, env, prefix))
        elif kind == "call":
            node = self.call(block, env, prefix, guards)
        elif kind == "drop":
            local, = block["place"]
            owner = env.pop(local)
            if not isinstance(owner, Owner):
                raise ValueError("drop without a modeled owner")
            capacity = env.pop(owner) if owner.sequence else literal(1)
            node = ("release", owner.site, capacity, follow(block["normal"]))
        else:
            raise ValueError(f"unsupported exit block {kind}")
        for guard in reversed(guards):
            node = ("decide", guard, node, "invalid")
        return node


def _derive(graph, width, law):
    paths = Paths(graph, width)
    initial = {i + 1: ("parameter", i) for i in range(len(paths.inputs))}
    program = paths.walk(0, initial, ())
    inputs = dict(paths.inputs)
    for i in range(len(paths.allocations)):
        inputs[f"failed{i}"] = BOOL
    result = paths.types[0]
    pair = re.fullmatch(r"std::result::Result<(\w+), \1>", result)
    output = word(pair[1] if pair else result, width)
    mode = law.get("mode", "safe")
    if mode not in ("safe", "cleanup"):
        raise ValueError("expected a safety or cleanup claim")
    clauses = {}
    for phase, types in (("requires", inputs), ("ensures", {**inputs, "kind": INT_SUFFIX_TYPES["u8"],
                                                           "result": output})):
        clause = parse_rust_contract_expr(law.get(phase, "true"), types, phase=phase, pointer_width=width)
        if clause["type"] != BOOL:
            raise ValueError("expected a boolean exit clause")
        clauses[phase] = [clause]
    limits = [1 << t["bits"] for t in inputs.values()]
    witness = law.get("witness", [0] * len(inputs))
    if len(witness) != len(inputs) or any(type(i) is not int or not 0 <= i < limit
                                         for i, limit in zip(witness, limits)):
        raise ValueError("witness must use target-width bit patterns")
    return {"inputs": list(inputs), "limits": limits, "allocations": list(paths.allocations),
            "library": list(paths.summaries.values()), "program": program, "contract": clauses, "mode": mode, "witness": witness}


def _validate_contracts(contracts, panic):
    if type(contracts) is not dict or not contracts or panic not in ("abort", "unwind"):
        raise ValueError("expected selected exits and a panic strategy")
    for name, law in contracts.items():
        if (type(name) is not str or not name.strip() or type(law) is not dict
                or set(law) - {"requires", "ensures", "witness", "mode"}
                or type(law.get("ensures")) is not str or not law["ensures"].strip()
                or type(law.get("requires", "true")) is not str
                or type(law.get("witness", [])) is not list):
            raise ValueError("expected a named exit contract with string clauses and a witness list")


def derive_exits(manifest_path, *, package, contracts, profile="dev", panic="unwind", target_dir=None):
    _validate_contracts(contracts, panic)
    bundle = extract_rust_shared_input(
        manifest_path, package=package, profile=profile, include_uncontracted=True,
        panic=panic, exit_roots=contracts, target_dir=target_dir,
    )
    selected, = bundle["profiles"]
    config = selected["configuration"]
    claims = {}
    for name, law in sorted(contracts.items()):
        unit, = [u for u in selected["units"] if u["qualified_name"] == name]
        graph = unit["source_receipt"].get("exits")
        if not graph:
            raise ValueError(f"{name}: unsupported MIR exit graph")
        if graph["unwinds"] != (panic == "unwind"):
            raise ValueError("compiler panic strategy differs from selection")
        claims[name] = {
            "graph": graph, "law": law, "source": unit["unit_fingerprint"],
            **_derive(graph, config["pointer_width"], law),
        }
    return {"profile": config, "panic": panic, "compiler": bundle["frontend"],
            "input": selected["input_fingerprint"], "claims": claims}
