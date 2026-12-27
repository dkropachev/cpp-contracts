"""Link a checked MIR suspension to the selected poll and cancellation code."""

from .event_machine import Machine, decode
from .event_object import require
from .frame import check_frame


def drop_glue(ty):
    return f"std::ptr::drop_glue::<{ty}> - shim(Some({ty}))"


def frame_mapping(frame, poll, cancel):
    checked = check_frame(frame)
    require(checked["status"] == "checked", checked.get("reason"))
    layout = poll["frame"]
    variants = frame["layout"]["variants"]
    require(frame["def_hash"] == poll["def_hash"] and frame["def_path"] == poll["instance"]
            and layout["tag_bytes"] == 1 and layout["tag"] < layout["size"]
            and len(variants) == len(layout["variants"]) and poll["instance"].endswith("::{closure#0}"),
            "missing direct-tag coroutine layout")
    function = poll["instance"].removesuffix("::{closure#0}")
    require(cancel["instance"] == drop_glue("{async fn body of " + function + "()}"), "wrong cancellation shim")
    mapping = {}
    for state in checked["states"].values():
        if state["phase"] != "cancel" or state["variant"] == 0:
            continue
        variant = state["variant"]
        pin = checked["awaits"][variant]["pin"]
        names = variants[variant]
        offsets = layout["variants"][variant]
        fields = dict(zip(names, offsets, strict=True))
        require(len(set(offsets+[layout["tag"]])) == len(offsets)+1 and all(o < layout["size"] for o in offsets)
                and names[pin["field"]] == pin["saved"] and pin["needs_drop"], "invalid coroutine storage")
        flags = []
        for index, offset in fields.items():
            value = state["values"][f"s{index}"]
            if index == pin["saved"]:
                require(value["owned"], "unowned pinned field")
            else:
                require(type(value["flag"]) is bool, "unsupported saved local")
                flags.append([offset, int(value["flag"])])
        record = dict(offset=fields[pin["saved"]], flags=flags, pin=pin)
        require(mapping.setdefault(variant, record) == record, "ambiguous saved flags")
    require(mapping.keys() == checked["awaits"].keys(), "missing reachable cancellation state")
    return dict(tag=layout["tag"], size=layout["size"], mapping=mapping, frame=checked["frame"])


class Paths:
    """Keep executed PCs and relocations for every reified event path."""

    def __init__(self, records):
        self.records = records
        self.code = {role: decode(row) for role, row in records.items()}
        self.runs = []

    def machine(self, role, **registers):
        m = Machine(self.records[role], self.code[role], registers=registers)
        self.runs.append(dict(role=role, path=m.path, calls=m.calls))
        return m
