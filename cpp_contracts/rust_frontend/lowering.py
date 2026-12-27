"""Reify the last MIR queried by codegen and any inline-only scalar sites."""

from .preservation import BOX, BOX_PAIR, FAT, STAGE, _Mir, _read, _slot, literal, word

END = "instance_mir"
PHASE = "Runtime(Optimized)"


def _layout(ty, width):
    """Geometry of typed slots in the admitted fragment, in bytes."""
    if ty in ("!", "()"):
        return [0, 1]
    if ty == "std::option::Option<u8>":
        return [2, 1]
    if ty in FAT:
        return [16, 8, 0, 8]
    if ty == BOX_PAIR:
        size = width // 8
        return [2 * size, size, 0, size]
    if ty.startswith("(") and ty.endswith(", bool)"):
        size = word(ty[1:].removesuffix(", bool)"), width)["bits"] // 8
        return [2 * size, size, 0, size]
    if ty == BOX or ty.startswith("&mut "):
        size = width // 8
    else:
        size = max(1, word(ty, width)["bits"] // 8)
    return [size, size]


def _geometry(graph, width):
    checks = []
    for ty, data in zip(graph["types"], graph["layouts"], strict=True):
        observed = [data["size"], data["align"], *data["offsets"]]
        checks.extend(zip(observed, _layout(ty, width), strict=True))
    return checks


def _consumer(region, join, local):
    """Require a shared normal continuation carrying this local unchanged.

    A later call can itself diverge or unwind. This check follows normal
    successors only and makes no progress claim for the enclosing function.
    """
    flow = region["continuation"]
    incoming = {b["block"] for b in region["blocks"]
                if b.get("target") == join or b.get("otherwise") == join
                or any(case["target"] == join for case in b.get("cases", []))}
    if not 0 <= join < len(flow) or set(flow[join]["predecessors"]) != incoming:
        raise ValueError("unexpected inline join predecessors")
    visited, sinks = set(), set()

    def follow(bb, path):
        if bb in path or not 0 <= bb < len(flow):
            raise ValueError("invalid normal path to inline consumer")
        if bb in visited:
            return
        visited.add(bb)
        step = flow[bb]
        if step["touches"]:
            use = step["consumer"]
            if not use or "fields" not in use or use["fields"].count({"move": [local]}) != 1:
                raise ValueError("inline output changed or missing at consumer")
            sinks.add(bb)
        elif step["normal"]:
            for target in step["normal"]:
                follow(target, (*path, bb))
        elif not step["unreachable"]:
            raise ValueError("missing normal inline consumer")

    follow(join, ())
    if len(sinks) != 1:
        raise ValueError("ambiguous inline output consumer")
    block, = sinks
    sink = flow[block]["consumer"]
    return dict(join=join, block=block, statement=flow[block]["first"], type=sink["type"],
                variant=sink["variant"], field=sink["fields"].index({"move": [local]}))


class _Optimized(_Mir):
    stage = "optimized"

    def inline(self, site):
        """A scalar live-in and one live-out, with no calls or effects.

        Retain physical local numbers. Each entry of an inlined region is
        an independent proof obligation, including any constant bypass.
        """
        graph = self.input[self.stage]
        if (site["phase"] != PHASE or site["def_hash"] != graph["def_hash"]
                or not site["unit"] or not site["owner_hash"] or not site["region"]
                or graph["arguments"] != 1 or graph["types"][0] != graph["types"][1]):
            raise ValueError("unsupported inlined instance or scope")
        ty = graph["types"][0]
        limit = 1 << word(ty, self.width)["bits"]
        self.types = site["region"]["types"]
        blocks = site["region"]["blocks"]

        def execute(block, src, dst, next_):
            if self.types[src] != ty or self.types[dst] != ty:
                raise ValueError("inlined scalar signature mismatch")
            for stmt in reversed(block["statements"]):
                if stmt["dest"] != [dst]:
                    raise ValueError("unexpected write in inline region")
                operation = self.statement(stmt, {src})
                if not operation or operation[0] != "assign":
                    raise ValueError("unsupported inline assignment")
                next_ = (*operation, next_)
            return next_

        if len(blocks) == 1 and blocks[0]["kind"] == "fallthrough":
            block, = blocks
            if len(block["statements"]) != 1:
                raise ValueError("expected a single assignment in an inline fallthrough")
            src, = block["previous"]["dest"]
            dst, = block["next"]["value"]["args"][0]["move"]
            node = execute(block, src, dst, ("mirExit", 0, _read(dst)))
            return [dict(program=node, entry=[_slot(src)], block=block["block"])]

        # The join overwrites the argument's local conditionally. The
        # optimizer may also thread constant definitions around the test.
        switch, = [b for b in blocks if b["kind"] == "switch"]
        case, = switch["cases"]
        src, = switch["previous"]["dest"]
        if (switch["statements"] or switch["discr"] != {"copy": [src]}
                or not 0 <= case["value"] < limit):
            raise ValueError("unsupported inline discriminator")
        by_id = {b["block"]: b for b in blocks}
        if len(by_id) != len(blocks):
            raise ValueError("ambiguous inline region")
        interior, exits = set(), set()
        result = ("mirExit", 0, _read(src))

        def branch(target):
            if target not in by_id:
                exits.add(target)
                return result
            block = by_id[target]
            if (block["kind"] != "goto" or block["index"] != 0 or block["predecessors"] != [switch["block"]]
                    or block["target"] in by_id):
                raise ValueError("unsupported inlined control flow")
            interior.add(target)
            exits.add(block["target"])
            return execute(block, src, src, result)

        program = ("choose", ("equal", _read(src), literal(case["value"])),
                   branch(case["target"]), branch(switch["otherwise"]))
        join, = exits
        paths = [dict(program=program, entry=[_slot(src)], block=switch["block"])]
        for block in blocks:
            if block is switch or block["block"] in interior:
                continue
            prev = block["previous"]
            if (block["kind"] != "goto" or block["target"] != join or prev["dest"] != [src]
                    or set(prev["value"]) != {ty} or not 0 <= prev["value"][ty] < limit):
                raise ValueError("unsupported inline bypass")
            paths.append(dict(program=execute(block, src, src, result), entry=[_slot(src)],
                              block=block["block"], constant=prev["value"][ty]))
        consumer = _consumer(site["region"], join, src)
        for path in paths:
            path["consumer"] = consumer
        return paths


def add_codegen(spec, units):
    profile = spec["profile"]
    settings = None
    for name, claim in spec["claims"].items():
        pair = claim["trees"]
        if not pair.get("optimized") or not pair.get("settings"):
            raise ValueError(f"{name}: missing optimized MIR or code generation disabled")
        if settings is not None and pair["settings"] != settings:
            raise ValueError("inconsistent MIR optimization settings")
        settings = pair["settings"]
        if (settings["mir_enable_passes"] or settings["inline_mir"] is not None
                or not settings["target_layout"] or settings["panic"] != ("unwind" if profile["unwinds"] else "abort")
                or settings["mir_opt_level"] != (1 if profile["opt_level"] == "No" else 2)
                or any(settings[k] != profile[k] for k in ("opt_level", "overflow_checks", "debug_assertions"))):
            raise ValueError("unsupported or inconsistent MIR transformation settings")

        initial, final = pair["mir"], pair["optimized"]
        arity = initial["arguments"]
        checks = []
        for graph, query, phase in ((initial, STAGE, "Runtime(PostCleanup)"), (final, END, PHASE)):
            if (graph["phase"] != phase or graph["query"] != query or graph["def_hash"] != claim["def_hash"]
                    or graph["unwinds"] != profile["unwinds"] or graph["arguments"] != arity
                    or graph["types"][:arity+1] != initial["types"][:arity+1]):
                raise ValueError("MIR instance, signature or phase mismatch")
            checks.extend(_geometry(graph, profile["pointer_width"]))
        target = _Optimized(units, name, profile)
        program = target.program()
        sites = pair.get("sites", [])
        if not pair["units"] and not sites:
            raise ValueError(f"{name}: no standalone or inlined codegen instance")
        if not pair["units"]:
            inventory = [tuple(entry) for entry in pair["inventory"]]
            actual = [(s["unit"], s["owner_hash"], s["owner"], s["scope"]) for s in sites]
            if len(set(inventory)) != len(inventory) or sorted(inventory) != sorted(actual):
                raise ValueError(f"{name}: incomplete or duplicated inline sites")
        fragments = []
        for i, site in enumerate(sites):
            for path in target.inline(site):
                fragments.append({"site": i, **path})
        claim.update(optimized=program, optimized_entry=target.entry, layout_checks=sorted(set(checks)),
                     fragments=fragments, optimized_library=sorted(target.library))
    spec.update(codegen_stage=END, transformations=settings)
