"""Translate a rustc-identified prefix split to checked length and success outputs."""

from itertools import count

BOOL = {"kind": "bool", "bits": 1, "signed": False}


def lower_cursor(fn):
    split = fn["cursor_split"]
    requested, cursor = fn["parameters"]
    word = requested["type"]
    cursor.update(name=cursor["name"] + ".len", type=word)
    ids = count()

    def node(op, source, ty=BOOL, **data):
        return {"op": op, "id": f"m{next(ids)}", "type": ty, "source": source, **data}

    def read(param):
        return node("parameter", param["source"], word, parameter=param["id"],
                    requires=["object-alive", "initialized"])

    def binary(op, source, left, right):
        ty = word if op == "-" else BOOL
        domain = {"type": ty, "arithmetic": "machine" if op == "-" else "non-arithmetic",
                  "overflow": "modulo-2^bits" if op == "-" else "not-applicable"}
        return node("binary", source, ty, operator=op, domain=domain, left=read(left), right=read(right),
                    requires=[], outcomes=["normal"])

    def branch(path):
        source = path["source"]
        value = node("literal", source, value=path["prefix"])
        remaining = binary("-", source, cursor, requested) if path["consumed"] else read(cursor)
        ret = node("return", source, value=value, state={cursor["id"]: remaining})
        if path["split"]:
            # split_at panics on invalid input even when both outputs are discarded.
            return node("assert", source, condition=binary("<=", source, requested, cursor),
                        failure="panic", then=ret)
        return ret

    test = binary(split["comparison"], split["source"], cursor, requested)
    stmt = node("if", split["source"], condition=test, then=branch(split["then"]),
                **{"else": branch(split["else"])})
    body = node("scope", fn["source"], statements=[stmt],
                cleanup={"order": "reverse-completed-declarations", "transition": "end-scalar-lifetime"})
    fn.update(extraction_status="extracted", body=body, dependencies=[], unsupported_reason=None,
              result_type=BOOL, mutable_parameters=[cursor["id"]])
