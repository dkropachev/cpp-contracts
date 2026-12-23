"""Rattle file checksums for early rejection of corrupt compiler artifacts."""

import struct


def checksum(payload):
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
