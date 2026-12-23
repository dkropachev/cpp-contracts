"""Offline MIR and RTO header comparison. No ABI or kernel result is issued."""

import hashlib
import struct

from .actions import BackendError
from .mir import _Bytes, _terms, _ty, _types, reify_mir_header


def _checksum(payload):
    """Rattle compiler/encoding/src/checksum.rt, including the final padded block."""
    mask = (1 << 64) - 1
    multiplier = 0x8F3AD52C69E41B7D

    def mix(state, word):
        bits = state ^ (word * 0xD6B14C937E25A8F7 & mask)
        return ((bits << 29) | (bits >> 35)) * multiplier & mask

    lanes = [multiplier] * 4
    for block in struct.iter_unpack("<4Q", payload + bytes(32 - len(payload) % 32)):
        lanes = [mix(lane, word) for lane, word in zip(lanes, block)]
    result = len(payload)
    for lane in lanes:
        result = mix(result, lane)
    return result.to_bytes(8, "little")


def _literal(values):
    if (type(values) is not list or len(values) > 65536
            or any(type(v) is not int or not 0 <= v < 256 for v in values)):
        raise BackendError("expected a bounded byte list")
    return bytes(values)


def _object_header(raw):
    if len(raw) < 12 or _checksum(raw[:-8]) != raw[-8:]:
        raise BackendError("object interface checksum differs")
    packed = _Bytes(raw[:-8])
    _, payload = packed.packed()
    function = _Bytes(payload)
    if packed.at != len(packed.data) or function.compact() != 0:
        raise BackendError("expected one nongeneric packed header")
    references = []
    _terms(function, references)
    arguments = _types(function, references)
    result = _ty(function, references)
    if function.data[function.at:] != bytes(3):
        raise BackendError("expected empty variables, Start entry and empty body")
    return references, arguments, result


def compare_mir_declaration(path, *, function_id, declaration):
    """Compare a retained function declaration with one MIR candidate.

    The caller binds the declaration to a separately decoded object. Permit
    only an unchanged initial term sequence. Resolve parameter and result
    references independently in each header. Keep every additional MIR term
    visible, including recipe requests outside the object interface.
    """
    if not isinstance(declaration, dict) or set(declaration) != {"symbol", "name", "interface"}:
        raise BackendError("incomplete object declaration")
    symbol = declaration["symbol"]
    if type(symbol) is not list or symbol != ["Function", function_id] or type(symbol[1]) is not int:
        raise BackendError("object function identifier differs")
    raw = _literal(declaration["interface"])
    references, arguments, result = _object_header(raw)
    candidate = reify_mir_header(path, function_id=function_id)
    if _literal(declaration["name"]) != bytes(candidate["name_bytes"]):
        raise BackendError("object function name differs")
    terms = candidate["term_references"]
    if references != terms[:len(references)]:
        raise BackendError("object term sequence differs from MIR prefix")
    if arguments != candidate["arguments"] or result != candidate["result"]:
        raise BackendError("object parameter or result types differ from MIR")
    return {"outcome": "unproved", "abi": "unresolved", "mir": candidate,
            "object_interface_sha256": hashlib.sha256(raw).hexdigest(),
            "object_terms": references, "remaining_mir_terms": terms[len(references):],
            "identical_header_payload": raw[:-8] == bytes(candidate["interface_bytes"])}
