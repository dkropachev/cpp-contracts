"""Fail-closed ABI, linking, and external runtime boundary validator and manifest builder.

Models target ABI contracts (Linux x86-64 System V ABI and Rattle internal ABI),
explicit four-category boundary classification (unwinding, allocation, assembly,
system_interfaces), strict trust accounting (no unproved internal function or
unknown external interface may silently enter the trusted set), and full
multi-axis invalidation over link inputs, runtime identities, ABI configuration,
external models, and optional ELF observations.

This module never fabricates an unconditional ``proved`` verdict. Executable
composition remains conditional on stated ABI, runtime, and model assumptions,
or explicitly ``unproved`` / ``unsupported`` whenever unresolved dependencies,
unproved internal functions, or unsupported boundaries remain.
"""

from dataclasses import dataclass
import json
from pathlib import Path
from typing import Mapping, Sequence

from .capture import CompositionError, _digest, _encoded, _implementation
from .elf import ELFError, inspect_elf_boundaries
from .selected import SelectedAbi, _file


SCHEMA_VERSION = 1
REPORT_KIND = "abi-linking-boundary-assessment"
REQUIRED_BOUNDARY_CATEGORIES = ("unwinding", "allocation", "assembly", "system_interfaces")
BOUNDARY_STATUSES = ("checked", "conditional", "unsupported")
SYMBOL_KINDS = ("internal_proved", "internal_unproved", "external_modeled")
COMPONENT_ROLES = ("object", "archive", "runtime", "rattle-object", "rattle-runtime", "foreign-object")
INTERNAL_COMPONENT_ROLES = frozenset({"object", "rattle-object"})
RUNTIME_KINDS = ("shared-library", "static-archive", "runtime-object", "kernel-abi", "loader")
ABI_CLASSES = ("integer", "sse", "memory", "void")
VALID_RELOCATIONS = frozenset({
    "R_X86_64_PC32",
    "R_X86_64_PLT32",
    "R_X86_64_64",
    "R_X86_64_GOTPCREL",
    "R_X86_64_GOTPCRELX",
    "R_X86_64_REX_GOTPCRELX",
    "R_X86_64_RELATIVE",
    "Near",
    "WordLow",
    "WordHigh",
    "Address",
    "NearOrStub",
    "AddressOrStub",
})


class AbiMismatchError(CompositionError):
    """Caller, callee, component, or target ABI contracts disagree."""


class TrustBoundaryError(CompositionError):
    """Unproved internal function, unknown external interface, or boundary violation."""


def _is_exact_int(value) -> bool:
    return type(value) is int


def _is_nonempty_str(value) -> bool:
    return type(value) is str and bool(value.strip())


def _is_power_of_two(value: int) -> bool:
    return _is_exact_int(value) and value > 0 and (value & (value - 1)) == 0


def _validate_str_tuple(values, label: str, *, allow_empty: bool = False) -> tuple[str, ...]:
    if not isinstance(values, tuple) or any(not _is_nonempty_str(item) for item in values):
        raise CompositionError(f"{label} must be a tuple of nonempty strings")
    if not allow_empty and not values:
        raise CompositionError(f"{label} must not be empty")
    if len(set(values)) != len(values):
        raise CompositionError(f"{label} contains duplicate entries")
    return values


@dataclass(frozen=True)
class AbiProfile:
    """Explicit target ABI contract for calling convention, registers, and stack."""

    profile_name: str
    target: str = "x86_64-linux"
    endianness: str = "little"
    word_bits: int = 64
    pointer_size_bytes: int = 8
    calling_convention: str = "sysv-amd64"
    int_arg_registers: tuple[str, ...] = ("rdi", "rsi", "rdx", "rcx", "r8", "r9")
    fp_arg_registers: tuple[str, ...] = ("xmm0", "xmm1", "xmm2", "xmm3", "xmm4", "xmm5", "xmm6", "xmm7")
    int_return_registers: tuple[str, ...] = ("rax", "rdx")
    fp_return_registers: tuple[str, ...] = ("xmm0", "xmm1")
    callee_saved_registers: tuple[str, ...] = ("rbx", "rbp", "r12", "r13", "r14", "r15")
    caller_saved_registers: tuple[str, ...] = ("rax", "rcx", "rdx", "rsi", "rdi", "r8", "r9", "r10", "r11")
    stack_alignment_bytes: int = 16
    entry_stack_mod_alignment: int = 8
    red_zone_bytes: int = 128

    def __post_init__(self):
        for field in ("profile_name", "target", "endianness", "calling_convention"):
            if not _is_nonempty_str(getattr(self, field)):
                raise CompositionError(f"ABI profile {field} must be a nonempty string")
        if self.endianness not in ("little", "big"):
            raise CompositionError("ABI endianness must be 'little' or 'big'")
        for field in ("word_bits", "pointer_size_bytes", "stack_alignment_bytes",
                      "entry_stack_mod_alignment", "red_zone_bytes"):
            if not _is_exact_int(getattr(self, field)):
                raise CompositionError(f"ABI profile {field} must be an exact integer")
        if self.word_bits not in (32, 64) or self.pointer_size_bytes != self.word_bits // 8:
            raise CompositionError("ABI word_bits and pointer_size_bytes are inconsistent")
        if not _is_power_of_two(self.stack_alignment_bytes):
            raise CompositionError("ABI stack_alignment_bytes must be a positive power of two")
        if not 0 <= self.entry_stack_mod_alignment < self.stack_alignment_bytes:
            raise CompositionError("ABI entry_stack_mod_alignment out of range")
        if self.red_zone_bytes < 0:
            raise CompositionError("ABI red_zone_bytes must be non-negative")
        _validate_str_tuple(self.int_arg_registers, "int_arg_registers")
        _validate_str_tuple(self.fp_arg_registers, "fp_arg_registers", allow_empty=True)
        _validate_str_tuple(self.int_return_registers, "int_return_registers")
        _validate_str_tuple(self.fp_return_registers, "fp_return_registers", allow_empty=True)
        _validate_str_tuple(self.callee_saved_registers, "callee_saved_registers")
        _validate_str_tuple(self.caller_saved_registers, "caller_saved_registers")
        if not set(self.callee_saved_registers).isdisjoint(self.caller_saved_registers):
            raise CompositionError("ABI callee_saved_registers and caller_saved_registers overlap")
        if not set(self.int_arg_registers) <= set(self.caller_saved_registers):
            raise CompositionError("ABI int_arg_registers must be caller-saved")
        if not set(self.int_return_registers) <= set(self.caller_saved_registers):
            raise CompositionError("ABI int_return_registers must be caller-saved")

    def to_dict(self) -> dict:
        return {
            "profile_name": self.profile_name,
            "target": self.target,
            "endianness": self.endianness,
            "word_bits": self.word_bits,
            "pointer_size_bytes": self.pointer_size_bytes,
            "calling_convention": self.calling_convention,
            "int_arg_registers": list(self.int_arg_registers),
            "fp_arg_registers": list(self.fp_arg_registers),
            "int_return_registers": list(self.int_return_registers),
            "fp_return_registers": list(self.fp_return_registers),
            "callee_saved_registers": list(self.callee_saved_registers),
            "caller_saved_registers": list(self.caller_saved_registers),
            "stack_alignment_bytes": self.stack_alignment_bytes,
            "entry_stack_mod_alignment": self.entry_stack_mod_alignment,
            "red_zone_bytes": self.red_zone_bytes,
        }

    def fingerprint(self) -> str:
        return _digest(_encoded(self.to_dict()))


LINUX_X86_64_SYSV_ABI = AbiProfile(
    profile_name="linux-x86_64-sysv",
    target="x86_64-linux",
    endianness="little",
    word_bits=64,
    pointer_size_bytes=8,
    calling_convention="sysv-amd64",
    int_arg_registers=("rdi", "rsi", "rdx", "rcx", "r8", "r9"),
    fp_arg_registers=("xmm0", "xmm1", "xmm2", "xmm3", "xmm4", "xmm5", "xmm6", "xmm7"),
    int_return_registers=("rax", "rdx"),
    fp_return_registers=("xmm0", "xmm1"),
    callee_saved_registers=("rbx", "rbp", "r12", "r13", "r14", "r15"),
    caller_saved_registers=("rax", "rcx", "rdx", "rsi", "rdi", "r8", "r9", "r10", "r11"),
    stack_alignment_bytes=16,
    entry_stack_mod_alignment=8,
    red_zone_bytes=128,
)

LINUX_X86_64_SYSV_NO_RED_ZONE_ABI = AbiProfile(
    profile_name="linux-x86_64-sysv-no-red-zone",
    target="x86_64-linux",
    endianness="little",
    word_bits=64,
    pointer_size_bytes=8,
    calling_convention="sysv-amd64",
    int_arg_registers=("rdi", "rsi", "rdx", "rcx", "r8", "r9"),
    fp_arg_registers=("xmm0", "xmm1", "xmm2", "xmm3", "xmm4", "xmm5", "xmm6", "xmm7"),
    int_return_registers=("rax", "rdx"),
    fp_return_registers=("xmm0", "xmm1"),
    callee_saved_registers=("rbx", "rbp", "r12", "r13", "r14", "r15"),
    caller_saved_registers=("rax", "rcx", "rdx", "rsi", "rdi", "r8", "r9", "r10", "r11"),
    stack_alignment_bytes=16,
    entry_stack_mod_alignment=8,
    red_zone_bytes=0,
)

RATTLE_X86_64_LINUX_ABI = AbiProfile(
    profile_name="rattle-x86_64-linux-internal",
    target="x86_64-linux",
    endianness="little",
    word_bits=64,
    pointer_size_bytes=8,
    calling_convention="Rattle.x64_refinement.specs.Convention/direct-way-0",
    int_arg_registers=("rdi", "rsi", "rdx", "rcx", "r8", "r9"),
    fp_arg_registers=(),
    int_return_registers=("rax",),
    fp_return_registers=(),
    callee_saved_registers=("rbx", "rbp", "r12", "r13", "r14", "r15"),
    caller_saved_registers=("rax", "rcx", "rdx", "rsi", "rdi", "r8", "r9", "r10", "r11"),
    stack_alignment_bytes=16,
    entry_stack_mod_alignment=8,
    red_zone_bytes=0,
)


def abi_profile_from_selected(selected: SelectedAbi) -> AbiProfile:
    """Convert the pinned ``SelectedAbi`` into a validated ``AbiProfile``."""
    if type(selected) is not SelectedAbi:
        raise AbiMismatchError("expected concrete SelectedAbi instance")
    if selected != SelectedAbi():
        raise AbiMismatchError("SelectedAbi deviates from the supported x86_64-linux Rattle profile")
    return RATTLE_X86_64_LINUX_ABI


def validate_sysv_abi(profile: AbiProfile) -> dict:
    """Strictly verify Linux x86-64 System V AMD64 ABI compliance."""
    if not isinstance(profile, AbiProfile):
        raise AbiMismatchError("expected AbiProfile instance")
    checks = [
        (profile.target == "x86_64-linux", "target must be x86_64-linux"),
        (profile.endianness == "little", "endianness must be little"),
        (profile.word_bits == 64 and profile.pointer_size_bytes == 8, "System V AMD64 requires 64-bit words and 8-byte pointers"),
        (profile.calling_convention == "sysv-amd64", "calling_convention must be sysv-amd64"),
        (profile.int_arg_registers == ("rdi", "rsi", "rdx", "rcx", "r8", "r9"),
         "integer argument registers must match System V AMD64 (rdi, rsi, rdx, rcx, r8, r9)"),
        (profile.fp_arg_registers == ("xmm0", "xmm1", "xmm2", "xmm3", "xmm4", "xmm5", "xmm6", "xmm7"),
         "floating-point argument registers must match System V AMD64 (xmm0..xmm7)"),
        (profile.int_return_registers == ("rax", "rdx"),
         "integer return registers must be (rax, rdx)"),
        (profile.fp_return_registers == ("xmm0", "xmm1"),
         "floating-point return registers must be (xmm0, xmm1)"),
        (profile.callee_saved_registers == ("rbx", "rbp", "r12", "r13", "r14", "r15"),
         "callee-saved registers must match System V AMD64 (rbx, rbp, r12..r15)"),
        (profile.stack_alignment_bytes == 16 and profile.entry_stack_mod_alignment == 8,
         "System V AMD64 requires 16-byte pre-call stack alignment (rsp % 16 == 8 on callee entry)"),
        (profile.red_zone_bytes in (0, 128),
         "System V AMD64 red_zone_bytes must be 128 (default) or 0 (-mno-red-zone)"),
    ]
    for ok, message in checks:
        if not ok:
            raise AbiMismatchError("Linux x86-64 System V ABI violation: " + message)
    return {
        "conforms_to": "linux-x86_64-sysv-amd64",
        "abi_fingerprint": profile.fingerprint(),
        "red_zone_bytes": profile.red_zone_bytes,
    }


@dataclass(frozen=True)
class AbiType:
    """Explicit ABI-classified parameter or return type."""

    name: str
    abi_class: str
    size_bytes: int
    align_bytes: int

    def __post_init__(self):
        if not _is_nonempty_str(self.name):
            raise CompositionError("AbiType name must be a nonempty string")
        if self.abi_class not in ABI_CLASSES:
            raise CompositionError("unknown ABI type class: " + str(self.abi_class))
        if not _is_exact_int(self.size_bytes) or not _is_exact_int(self.align_bytes):
            raise CompositionError("AbiType size_bytes and align_bytes must be exact integers")
        if self.abi_class == "void":
            if self.size_bytes != 0 or self.align_bytes != 0:
                raise CompositionError("void AbiType must have size 0 and align 0")
            return
        if self.size_bytes <= 0 or not _is_power_of_two(self.align_bytes):
            raise CompositionError("non-void AbiType needs positive size and power-of-two alignment")
        if self.size_bytes % self.align_bytes != 0:
            raise CompositionError("AbiType size_bytes must be a multiple of align_bytes")
        if self.abi_class in ("integer", "sse") and self.size_bytes > 16:
            raise AbiMismatchError("integer/sse ABI class cannot exceed 16 bytes; use 'memory' class")

    def to_dict(self) -> dict:
        return {
            "name": self.name,
            "abi_class": self.abi_class,
            "size_bytes": self.size_bytes,
            "align_bytes": self.align_bytes,
        }


VOID_TYPE = AbiType("void", "void", 0, 0)
U8_TYPE = AbiType("u8", "integer", 1, 1)
U32_TYPE = AbiType("u32", "integer", 4, 4)
I32_TYPE = AbiType("i32", "integer", 4, 4)
U64_TYPE = AbiType("u64", "integer", 8, 8)
I64_TYPE = AbiType("i64", "integer", 8, 8)
PTR_TYPE = AbiType("ptr", "integer", 8, 8)
F64_TYPE = AbiType("f64", "sse", 8, 8)
STRUCT_16_INT_TYPE = AbiType("struct16_int", "integer", 16, 8)
STRUCT_24_MEM_TYPE = AbiType("struct24_mem", "memory", 24, 8)


@dataclass(frozen=True)
class CallSignature:
    """Typed function signature for ABI lowering and cross-component checks."""

    parameters: tuple[AbiType, ...]
    return_type: AbiType
    variadic: bool = False
    noexcept: bool = True

    def __post_init__(self):
        if not isinstance(self.parameters, tuple) or any(not isinstance(p, AbiType) for p in self.parameters):
            raise CompositionError("CallSignature parameters must be a tuple of AbiType")
        if any(p.abi_class == "void" for p in self.parameters):
            raise CompositionError("CallSignature parameters cannot include void")
        if not isinstance(self.return_type, AbiType):
            raise CompositionError("CallSignature return_type must be an AbiType")
        if type(self.variadic) is not bool or type(self.noexcept) is not bool:
            raise CompositionError("CallSignature variadic and noexcept must be booleans")

    def to_dict(self) -> dict:
        return {
            "parameters": [p.to_dict() for p in self.parameters],
            "return_type": self.return_type.to_dict(),
            "variadic": self.variadic,
            "noexcept": self.noexcept,
        }


def lower_call_signature(signature: CallSignature, abi: AbiProfile) -> dict:
    """Compute exact register/stack argument and return locations under ``abi``."""
    if not isinstance(signature, CallSignature) or not isinstance(abi, AbiProfile):
        raise AbiMismatchError("lower_call_signature requires CallSignature and AbiProfile")
    int_index = 0
    fp_index = 0
    stack_offset = abi.entry_stack_mod_alignment
    return_location = {}

    if signature.return_type.abi_class == "void":
        return_location = {"passing": "void", "registers": []}
    elif signature.return_type.abi_class == "memory":
        # Hidden sret pointer is passed in the first integer argument register
        # and returned in the first integer return register.
        if not abi.int_arg_registers or not abi.int_return_registers:
            raise AbiMismatchError("ABI lacks integer registers for hidden sret return")
        return_location = {
            "passing": "hidden_sret",
            "sret_arg_register": abi.int_arg_registers[0],
            "registers": [abi.int_return_registers[0]],
            "size_bytes": signature.return_type.size_bytes,
            "align_bytes": signature.return_type.align_bytes,
        }
        int_index = 1
    elif signature.return_type.abi_class == "integer":
        slots = (signature.return_type.size_bytes + 7) // 8
        if slots > len(abi.int_return_registers):
            raise AbiMismatchError("ABI lacks integer return registers for " + signature.return_type.name)
        return_location = {"passing": "registers", "registers": list(abi.int_return_registers[:slots])}
    else:
        slots = (signature.return_type.size_bytes + 7) // 8
        if slots > len(abi.fp_return_registers):
            raise AbiMismatchError("ABI lacks floating-point return registers for " + signature.return_type.name)
        return_location = {"passing": "registers", "registers": list(abi.fp_return_registers[:slots])}

    parameter_locations = []
    for index, param in enumerate(signature.parameters):
        if param.abi_class == "integer":
            slots = (param.size_bytes + 7) // 8
            if int_index + slots <= len(abi.int_arg_registers):
                regs = list(abi.int_arg_registers[int_index:int_index + slots])
                int_index += slots
                parameter_locations.append({"index": index, "type": param.name, "passing": "registers", "registers": regs})
                continue
        elif param.abi_class == "sse":
            slots = (param.size_bytes + 7) // 8
            if fp_index + slots <= len(abi.fp_arg_registers):
                regs = list(abi.fp_arg_registers[fp_index:fp_index + slots])
                fp_index += slots
                parameter_locations.append({"index": index, "type": param.name, "passing": "registers", "registers": regs})
                continue
        slot_align = max(8, param.align_bytes)
        # Align relative to stack slot base (rsp + entry_stack_mod_alignment)
        rel = stack_offset - abi.entry_stack_mod_alignment
        aligned_rel = (rel + slot_align - 1) // slot_align * slot_align
        slot_start = abi.entry_stack_mod_alignment + aligned_rel
        slot_size = (param.size_bytes + 7) // 8 * 8
        stack_offset = slot_start + slot_size
        parameter_locations.append({
            "index": index,
            "type": param.name,
            "passing": "stack",
            "stack_offset_from_entry_rsp": slot_start,
            "stack_size_bytes": slot_size,
        })

    stack_arg_bytes = stack_offset - abi.entry_stack_mod_alignment
    rem = stack_arg_bytes % abi.stack_alignment_bytes
    call_site_alignment_pad = 0 if rem == 0 else abi.stack_alignment_bytes - rem
    return {
        "abi_fingerprint": abi.fingerprint(),
        "parameters": parameter_locations,
        "return": return_location,
        "stack_arg_bytes": stack_arg_bytes,
        "call_site_alignment_pad": call_site_alignment_pad,
        "stack_alignment_bytes": abi.stack_alignment_bytes,
        "entry_stack_mod_alignment": abi.entry_stack_mod_alignment,
        "callee_saved_preserved": list(abi.callee_saved_registers),
        "red_zone_bytes": abi.red_zone_bytes,
        "variadic": signature.variadic,
        "requires_al_sse_count": signature.variadic,
        "sse_register_args_used": fp_index,
        "noexcept": signature.noexcept,
    }


@dataclass(frozen=True)
class DefinedSymbol:
    """Symbol defined by a linked component with explicit proof/model status."""

    name: str
    kind: str
    signature: CallSignature
    abi: AbiProfile
    proof_ref: str | None = None
    external_model: str | None = None

    def __post_init__(self):
        if not _is_nonempty_str(self.name):
            raise CompositionError("DefinedSymbol name must be a nonempty string")
        if self.kind not in SYMBOL_KINDS:
            raise TrustBoundaryError("invalid DefinedSymbol kind: " + str(self.kind))
        if not isinstance(self.signature, CallSignature):
            raise CompositionError("DefinedSymbol requires CallSignature")
        if not isinstance(self.abi, AbiProfile):
            raise CompositionError("DefinedSymbol requires AbiProfile")
        if self.kind == "internal_proved":
            if not _is_nonempty_str(self.proof_ref) or self.external_model is not None:
                raise TrustBoundaryError(
                    f"internal_proved symbol '{self.name}' requires proof_ref and forbids external_model"
                )
        elif self.kind == "internal_unproved":
            if self.proof_ref is not None or self.external_model is not None:
                raise TrustBoundaryError(
                    f"internal_unproved symbol '{self.name}' cannot carry proof_ref or external_model"
                )
        elif self.kind == "external_modeled":
            if not _is_nonempty_str(self.external_model) or self.proof_ref is not None:
                raise TrustBoundaryError(
                    f"external_modeled symbol '{self.name}' requires external_model and forbids proof_ref"
                )


@dataclass(frozen=True)
class ImportedSymbol:
    """Symbol imported by a linked component with expected ABI and relocation."""

    name: str
    signature: CallSignature
    abi: AbiProfile
    relocation_kind: str = "R_X86_64_PLT32"

    def __post_init__(self):
        if not _is_nonempty_str(self.name):
            raise CompositionError("ImportedSymbol name must be a nonempty string")
        if not isinstance(self.signature, CallSignature):
            raise CompositionError("ImportedSymbol requires CallSignature")
        if not isinstance(self.abi, AbiProfile):
            raise CompositionError("ImportedSymbol requires AbiProfile")
        if self.relocation_kind not in VALID_RELOCATIONS:
            raise AbiMismatchError("unsupported relocation kind: " + str(self.relocation_kind))


@dataclass(frozen=True)
class LinkedComponent:
    """Ordered object/archive/runtime input participating in link composition."""

    name: str
    role: str
    path: Path
    abi: AbiProfile
    defined_symbols: tuple[DefinedSymbol, ...] = ()
    imported_symbols: tuple[ImportedSymbol, ...] = ()
    boundary_uses: tuple[str, ...] = ()

    def __post_init__(self):
        if not _is_nonempty_str(self.name):
            raise CompositionError("LinkedComponent name must be a nonempty string")
        if self.role not in COMPONENT_ROLES:
            raise CompositionError("unknown LinkedComponent role: " + str(self.role))
        if not isinstance(self.path, (Path, str)):
            raise CompositionError("LinkedComponent path must be a Path or str")
        if not isinstance(self.abi, AbiProfile):
            raise CompositionError("LinkedComponent requires AbiProfile")
        if not isinstance(self.defined_symbols, tuple) or any(not isinstance(s, DefinedSymbol) for s in self.defined_symbols):
            raise CompositionError("defined_symbols must be a tuple of DefinedSymbol")
        if not isinstance(self.imported_symbols, tuple) or any(not isinstance(s, ImportedSymbol) for s in self.imported_symbols):
            raise CompositionError("imported_symbols must be a tuple of ImportedSymbol")
        if not isinstance(self.boundary_uses, tuple) or any(b not in REQUIRED_BOUNDARY_CATEGORIES for b in self.boundary_uses):
            raise TrustBoundaryError("boundary_uses entries must be known boundary categories")
        if len(set(self.boundary_uses)) != len(self.boundary_uses):
            raise CompositionError("duplicate boundary_uses in component: " + self.name)


@dataclass(frozen=True)
class RuntimeIdentity:
    """Explicit identity for a runtime library, loader, or kernel ABI dependency."""

    name: str
    version: str
    kind: str
    path: Path | None = None
    declared_digest: str | None = None
    abi: AbiProfile | None = None

    def __post_init__(self):
        if not _is_nonempty_str(self.name) or not _is_nonempty_str(self.version):
            raise CompositionError("RuntimeIdentity requires nonempty name and version")
        if self.kind not in RUNTIME_KINDS:
            raise CompositionError("unknown RuntimeIdentity kind: " + str(self.kind))
        if self.path is None and not _is_nonempty_str(self.declared_digest):
            raise CompositionError("RuntimeIdentity requires a file path or explicit declared_digest")
        if self.declared_digest is not None and not _is_nonempty_str(self.declared_digest):
            raise CompositionError("RuntimeIdentity declared_digest must be nonempty when provided")
        if self.abi is not None and not isinstance(self.abi, AbiProfile):
            raise CompositionError("RuntimeIdentity abi must be an AbiProfile or None")


@dataclass(frozen=True)
class ExternalModelSpec:
    """File-backed external model covering named external interfaces or boundaries."""

    name: str
    path: Path
    declared_interfaces: tuple[str, ...] = ()
    signatures: Mapping[str, CallSignature] | None = None
    abi: AbiProfile | None = None
    justification: str = ""

    def __post_init__(self):
        if not _is_nonempty_str(self.name):
            raise CompositionError("ExternalModelSpec requires a nonempty name")
        if not isinstance(self.path, (Path, str)):
            raise CompositionError("ExternalModelSpec requires a Path or str")
        _validate_str_tuple(self.declared_interfaces, "declared_interfaces", allow_empty=True)
        if self.signatures is not None:
            if not isinstance(self.signatures, Mapping):
                raise CompositionError("ExternalModelSpec signatures must be a mapping")
            for sym, sig in self.signatures.items():
                if sym not in self.declared_interfaces:
                    raise TrustBoundaryError(
                        f"signature provided for undeclared interface '{sym}' in model '{self.name}'"
                    )
                if not isinstance(sig, CallSignature):
                    raise CompositionError("ExternalModelSpec signature must be CallSignature")
        if self.abi is not None and not isinstance(self.abi, AbiProfile):
            raise CompositionError("ExternalModelSpec abi must be an AbiProfile or None")
        if type(self.justification) is not str:
            raise CompositionError("ExternalModelSpec justification must be a string")


@dataclass(frozen=True)
class TrustedExternalDeclaration:
    """Explicit opt-in declaration binding an external symbol to a hashed model."""

    symbol: str
    external_model: str
    component: str
    justification: str

    def __post_init__(self):
        for field in ("symbol", "external_model", "component", "justification"):
            if not _is_nonempty_str(getattr(self, field)):
                raise TrustBoundaryError(f"TrustedExternalDeclaration {field} must be a nonempty string")


@dataclass(frozen=True)
class BoundaryClassification:
    """Explicit treatment for one of the four required boundary categories."""

    category: str
    status: str
    treatment: str
    model_name: str | None = None
    checked_obligation: str | None = None
    assumptions: tuple[str, ...] = ()
    reason: str | None = None

    def __post_init__(self):
        if self.category not in REQUIRED_BOUNDARY_CATEGORIES:
            raise TrustBoundaryError("unknown boundary category: " + str(self.category))
        if self.status not in BOUNDARY_STATUSES:
            raise TrustBoundaryError(
                f"invalid status '{self.status}' for boundary '{self.category}'; "
                f"allowed statuses are {BOUNDARY_STATUSES} (never 'proved')"
            )
        if not _is_nonempty_str(self.treatment):
            raise TrustBoundaryError(f"boundary '{self.category}' requires nonempty treatment")
        if self.status == "checked":
            if not _is_nonempty_str(self.model_name) or not _is_nonempty_str(self.checked_obligation):
                raise TrustBoundaryError(
                    f"checked boundary '{self.category}' requires model_name and checked_obligation"
                )
        elif self.status == "conditional":
            _validate_str_tuple(self.assumptions, f"{self.category}.assumptions", allow_empty=False)
        elif self.status == "unsupported":
            if not _is_nonempty_str(self.reason):
                raise TrustBoundaryError(f"unsupported boundary '{self.category}' requires a nonempty reason")


def default_closed_boundaries() -> dict[str, BoundaryClassification]:
    """Fail-closed default boundary map matching the pinned closed Rattle route."""
    return {
        "unwinding": BoundaryClassification(
            category="unwinding",
            status="unsupported",
            treatment="C++ stack unwinding and EH tables are outside the closed route",
            reason="ordinary C++ unwinding has no checked adapter",
        ),
        "allocation": BoundaryClassification(
            category="allocation",
            status="conditional",
            treatment="bounded by pinned runtime allocator wrappers and overflow/memory-refusal model",
            assumptions=(
                "pinned runtime allocator wrappers preserve declared object layout",
                "Linux may refuse memory; resource bounds are totals over the run",
            ),
        ),
        "assembly": BoundaryClassification(
            category="assembly",
            status="unsupported",
            treatment="user inline assembly is outside the closed route",
            reason="user inline assembly has no checked semantic adapter",
        ),
        "system_interfaces": BoundaryClassification(
            category="system_interfaces",
            status="conditional",
            treatment="bounded by pinned Linux x86-64 syscall, loader, and environment model",
            assumptions=(
                "Linux x86-64 kernel and hardware satisfy the pinned x86-model conditions",
                "program avoids excluded process-memory, device, and proc/sys interfaces",
            ),
        ),
    }


def _snapshot_external_models(external_models: Sequence[ExternalModelSpec], abi: AbiProfile) -> tuple[list[dict], dict[str, dict], dict[str, ExternalModelSpec]]:
    records = []
    by_name = {}
    specs_by_name = {}
    for spec in external_models:
        if not isinstance(spec, ExternalModelSpec):
            raise CompositionError("external_models must contain ExternalModelSpec instances")
        if spec.name in by_name:
            raise CompositionError("duplicate external model name: " + spec.name)
        if spec.abi is not None and spec.abi != abi:
            raise AbiMismatchError(f"external model '{spec.name}' ABI differs from target profile")
        file_info = _file(spec.path)
        record = {
            "name": spec.name,
            **file_info,
            "declared_interfaces": list(spec.declared_interfaces),
            "abi_fingerprint": None if spec.abi is None else spec.abi.fingerprint(),
            "justification": spec.justification,
        }
        by_name[spec.name] = record
        specs_by_name[spec.name] = spec
        records.append(record)
    records.sort(key=lambda item: item["name"])
    return records, by_name, specs_by_name


def _snapshot_runtimes(runtime_identities: Sequence[RuntimeIdentity], abi: AbiProfile) -> list[dict]:
    records = []
    seen = set()
    for item in runtime_identities:
        if not isinstance(item, RuntimeIdentity):
            raise CompositionError("runtime_identities must contain RuntimeIdentity instances")
        key = (item.name, item.version, item.kind)
        if key in seen:
            raise CompositionError(f"duplicate runtime identity: {item.name}@{item.version} ({item.kind})")
        seen.add(key)
        if item.abi is not None and item.abi != abi:
            raise AbiMismatchError(f"runtime '{item.name}' ABI differs from target profile")
        if item.path is not None:
            file_info = _file(item.path)
            if item.declared_digest is not None and file_info["sha256"] != item.declared_digest:
                raise CompositionError(f"runtime '{item.name}' bytes differ from declared_digest")
            digest = file_info["sha256"]
        else:
            file_info = {"path": None, "resolved_path": None, "size": None, "sha256": item.declared_digest}
            digest = item.declared_digest
        records.append({
            "name": item.name,
            "version": item.version,
            "kind": item.kind,
            **file_info,
            "identity_sha256": digest,
            "abi_fingerprint": None if item.abi is None else item.abi.fingerprint(),
        })
    return records


def _inspect_executable(executable: Path | None) -> dict | None:
    if executable is None:
        return None
    file_info = _file(executable)
    data = Path(file_info["resolved_path"]).read_bytes()
    if _digest(data) != file_info["sha256"]:
        raise CompositionError("executable changed during ELF boundary inspection")
    try:
        obs = inspect_elf_boundaries(data)
    except (ELFError, UnicodeError) as exc:
        obs = {"kind": "elf-boundary-observations", "error": str(exc), "sha256": file_info["sha256"],
               "size": file_info["size"], "machine_code_or_loader_correspondence": "unproved"}
    return {"file": file_info, "observations": obs}


def _build_assessment(
    *,
    abi: AbiProfile,
    components: Sequence[LinkedComponent],
    runtime_identities: Sequence[RuntimeIdentity],
    boundaries: Mapping[str, BoundaryClassification],
    external_models: Sequence[ExternalModelSpec],
    trusted_external_declarations: Sequence[TrustedExternalDeclaration],
    executable: Path | None,
    require_sysv_abi: bool,
    allow_dynamic_elf: bool,
) -> dict:
    if not isinstance(abi, AbiProfile):
        raise AbiMismatchError("abi must be an AbiProfile instance")
    sysv_check = validate_sysv_abi(abi) if require_sysv_abi else None

    if not isinstance(boundaries, Mapping):
        raise TrustBoundaryError("boundaries must be a mapping covering all four required categories")
    missing_categories = [c for c in REQUIRED_BOUNDARY_CATEGORIES if c not in boundaries]
    extra_categories = [c for c in boundaries if c not in REQUIRED_BOUNDARY_CATEGORIES]
    if missing_categories or extra_categories:
        raise TrustBoundaryError(
            f"boundaries must cover exactly {REQUIRED_BOUNDARY_CATEGORIES}; "
            f"missing={missing_categories}, extra={extra_categories}"
        )

    model_records, models_by_name, specs_by_name = _snapshot_external_models(external_models, abi)
    runtime_records = _snapshot_runtimes(runtime_identities, abi)
    elf_record = _inspect_executable(executable)

    # 1. Hash ordered link inputs and collect all defined symbols.
    link_inputs = []
    defined_by_name: dict[str, tuple[LinkedComponent, DefinedSymbol]] = {}
    internal_symbol_names: set[str] = set()
    unproved_internal_functions = []
    trusted_external_map: dict[str, dict] = {}
    unsupported_blockers = []
    incomplete_blockers = []

    components_list = list(components)
    if not components_list:
        unsupported_blockers.append("ordered link inputs are empty; no object/runtime closure supplied")

    for index, comp in enumerate(components_list):
        if not isinstance(comp, LinkedComponent):
            raise CompositionError("components must contain LinkedComponent instances")
        if comp.abi != abi:
            raise AbiMismatchError(
                f"component '{comp.name}' ABI '{comp.abi.profile_name}' disagrees with target ABI '{abi.profile_name}'"
            )
        file_info = _file(comp.path)
        link_inputs.append({
            "index": index,
            "name": comp.name,
            "role": comp.role,
            **file_info,
            "abi_fingerprint": comp.abi.fingerprint(),
            "boundary_uses": list(comp.boundary_uses),
        })
        if comp.role == "foreign-object":
            unsupported_blockers.append(f"foreign-object link input '{comp.name}' is outside the closed verified envelope")
        for sym in comp.defined_symbols:
            if sym.abi != comp.abi or sym.abi != abi:
                raise AbiMismatchError(
                    f"defined symbol '{sym.name}' in '{comp.name}' disagrees with component/target ABI"
                )
            if sym.name in defined_by_name:
                existing_comp, _ = defined_by_name[sym.name]
                raise CompositionError(
                    f"duplicate symbol definition '{sym.name}' in '{existing_comp.name}' and '{comp.name}'"
                )
            if sym.kind == "external_modeled":
                if comp.role in INTERNAL_COMPONENT_ROLES:
                    raise TrustBoundaryError(
                        f"internal component '{comp.name}' cannot disguise symbol '{sym.name}' as external_modeled"
                    )
                model = models_by_name.get(sym.external_model)
                if model is None:
                    raise TrustBoundaryError(
                        f"external_modeled symbol '{sym.name}' references unknown external model '{sym.external_model}'"
                    )
                if sym.name not in model["declared_interfaces"]:
                    raise TrustBoundaryError(
                        f"external_modeled symbol '{sym.name}' is not declared in model '{sym.external_model}'"
                    )
                spec = specs_by_name[sym.external_model]
                if spec.signatures and sym.name in spec.signatures and spec.signatures[sym.name] != sym.signature:
                    raise AbiMismatchError(
                        f"external_modeled symbol '{sym.name}' signature disagrees with model '{sym.external_model}'"
                    )
                trusted_external_map[sym.name] = {
                    "symbol": sym.name,
                    "component": comp.name,
                    "external_model": sym.external_model,
                    "model_sha256": model["sha256"],
                    "signature": sym.signature.to_dict(),
                    "justification": spec.justification or f"modeled external symbol in {comp.name}",
                }
            else:
                if comp.role == "foreign-object" and sym.kind == "internal_proved":
                    raise TrustBoundaryError(
                        f"foreign-object '{comp.name}' cannot declare internal_proved symbol '{sym.name}'"
                    )
                internal_symbol_names.add(sym.name)
                if sym.kind == "internal_unproved":
                    unproved_internal_functions.append({
                        "symbol": sym.name,
                        "component": comp.name,
                        "signature": sym.signature.to_dict(),
                        "reason": "internal function lacks proof evidence; never promoted to trusted external set",
                    })
                    incomplete_blockers.append(f"unproved internal function: {sym.name} ({comp.name})")
            # Validate signature lowering under target ABI even for unused definitions.
            lower_call_signature(sym.signature, sym.abi)
            defined_by_name[sym.name] = (comp, sym)

    # 2. Enforce strict trust accounting: internal functions can NEVER enter external models or trusted set.
    for spec in external_models:
        overlap = sorted(set(spec.declared_interfaces) & internal_symbol_names)
        if overlap:
            raise TrustBoundaryError(
                f"internal function(s) {overlap} cannot be declared in external model '{spec.name}'"
            )

    trusted_decl_by_symbol: dict[str, TrustedExternalDeclaration] = {}
    for decl in trusted_external_declarations:
        if not isinstance(decl, TrustedExternalDeclaration):
            raise TrustBoundaryError("trusted_external_declarations must contain TrustedExternalDeclaration instances")
        if decl.symbol in internal_symbol_names:
            raise TrustBoundaryError(
                f"internal function '{decl.symbol}' cannot be reclassified as a trusted external interface"
            )
        if decl.symbol in trusted_decl_by_symbol:
            raise TrustBoundaryError(f"duplicate trusted external declaration for '{decl.symbol}'")
        model = models_by_name.get(decl.external_model)
        if model is None:
            raise TrustBoundaryError(
                f"unknown external model '{decl.external_model}' for trusted interface '{decl.symbol}'"
            )
        if decl.symbol not in model["declared_interfaces"]:
            raise TrustBoundaryError(
                f"unknown/undeclared external interface '{decl.symbol}' not listed in model '{decl.external_model}'"
            )
        if decl.symbol in trusted_external_map:
            existing = trusted_external_map[decl.symbol]
            if existing["external_model"] != decl.external_model or existing["component"] != decl.component:
                raise TrustBoundaryError(
                    f"conflicting external model/component declaration for trusted symbol '{decl.symbol}'"
                )
        trusted_decl_by_symbol[decl.symbol] = decl
        spec = specs_by_name[decl.external_model]
        declared_sig = None if not spec.signatures else spec.signatures.get(decl.symbol)
        trusted_external_map[decl.symbol] = {
            "symbol": decl.symbol,
            "component": decl.component,
            "external_model": decl.external_model,
            "model_sha256": model["sha256"],
            "signature": None if declared_sig is None else declared_sig.to_dict(),
            "justification": decl.justification,
        }

    # 3. Resolve imports, relocations, call edges, and unresolved dependencies.
    call_edges = []
    unresolved_dependencies = []
    unresolved_signatures: dict[str, CallSignature] = {}

    for comp in components_list:
        seen_imports = set()
        for imp in comp.imported_symbols:
            if imp.name in seen_imports:
                raise CompositionError(f"duplicate import '{imp.name}' in component '{comp.name}'")
            seen_imports.add(imp.name)
            if imp.abi != comp.abi or imp.abi != abi:
                raise AbiMismatchError(
                    f"import '{imp.name}' in '{comp.name}' ABI '{imp.abi.profile_name}' "
                    f"disagrees with target ABI '{abi.profile_name}'"
                )
            caller_lowering = lower_call_signature(imp.signature, imp.abi)
            if imp.name in defined_by_name:
                provider_comp, provider_sym = defined_by_name[imp.name]
                if imp.abi != provider_sym.abi:
                    raise AbiMismatchError(
                        f"ABI mismatch on call '{comp.name}' -> '{provider_comp.name}:{imp.name}'"
                    )
                if imp.signature != provider_sym.signature:
                    raise AbiMismatchError(
                        f"signature mismatch on call '{comp.name}' -> '{provider_comp.name}:{imp.name}'"
                    )
                callee_lowering = lower_call_signature(provider_sym.signature, provider_sym.abi)
                if caller_lowering != callee_lowering:
                    raise AbiMismatchError(
                        f"ABI lowering mismatch on call '{comp.name}' -> '{provider_comp.name}:{imp.name}'"
                    )
                edge_status = (
                    "resolved_proved" if provider_sym.kind == "internal_proved"
                    else "resolved_unproved_internal" if provider_sym.kind == "internal_unproved"
                    else "resolved_modeled_external"
                )
                call_edges.append({
                    "caller_component": comp.name,
                    "callee_component": provider_comp.name,
                    "symbol": imp.name,
                    "relocation_kind": imp.relocation_kind,
                    "callee_kind": provider_sym.kind,
                    "status": edge_status,
                    "abi_lowering": caller_lowering,
                })
            elif imp.name in trusted_decl_by_symbol:
                decl = trusted_decl_by_symbol[imp.name]
                spec = specs_by_name[decl.external_model]
                if spec.signatures and imp.name in spec.signatures and spec.signatures[imp.name] != imp.signature:
                    raise AbiMismatchError(
                        f"call to trusted external '{imp.name}' from '{comp.name}' disagrees with model signature"
                    )
                call_edges.append({
                    "caller_component": comp.name,
                    "callee_component": decl.component,
                    "symbol": imp.name,
                    "relocation_kind": imp.relocation_kind,
                    "callee_kind": "external_modeled",
                    "status": "resolved_modeled_external",
                    "abi_lowering": caller_lowering,
                })
                if trusted_external_map[imp.name]["signature"] is None:
                    trusted_external_map[imp.name]["signature"] = imp.signature.to_dict()
            else:
                prior_sig = unresolved_signatures.setdefault(imp.name, imp.signature)
                if prior_sig != imp.signature:
                    raise AbiMismatchError(
                        f"conflicting signatures for unresolved external symbol '{imp.name}'"
                    )
                unresolved_dependencies.append({
                    "symbol": imp.name,
                    "consumer": comp.name,
                    "signature": imp.signature.to_dict(),
                    "abi_fingerprint": imp.abi.fingerprint(),
                    "relocation_kind": imp.relocation_kind,
                    "status": "unresolved",
                    "reason": "no linked definition or explicitly declared external model; never silently trusted",
                })
                incomplete_blockers.append(f"unresolved dependency: {imp.name} (required by {comp.name})")

    # 4. Validate and record all four mandatory boundary categories.
    boundary_records = {}
    for category in REQUIRED_BOUNDARY_CATEGORIES:
        entry = boundaries[category]
        if not isinstance(entry, BoundaryClassification) or entry.category != category:
            raise TrustBoundaryError(f"boundary '{category}' must be a matching BoundaryClassification")
        model_sha256 = None
        if entry.status == "checked":
            model = models_by_name.get(entry.model_name)
            if model is None:
                raise TrustBoundaryError(
                    f"checked boundary '{category}' references unknown external model '{entry.model_name}'"
                )
            model_sha256 = model["sha256"]
        observed_components = [comp.name for comp in components_list if category in comp.boundary_uses]
        record = {
            "category": category,
            "status": entry.status,
            "treatment": entry.treatment,
            "model_name": entry.model_name,
            "model_sha256": model_sha256,
            "checked_obligation": entry.checked_obligation,
            "assumptions": list(entry.assumptions),
            "reason": entry.reason,
            "observed_components": observed_components,
        }
        boundary_records[category] = record
        if entry.status == "unsupported":
            unsupported_blockers.append(f"unsupported boundary '{category}': {entry.reason}")

    # 5. Incorporate ELF boundary observations if an executable was supplied.
    if elf_record is not None:
        obs = elf_record["observations"]
        if "error" in obs:
            unsupported_blockers.append("unsupported ELF envelope: " + obs["error"])
        else:
            if not obs["entry_in_executable_segment"]:
                unsupported_blockers.append("ELF entry point is outside executable load segments")
            if obs["executable_stack"]:
                unsupported_blockers.append("ELF requests an executable stack (PT_GNU_STACK PF_X)")
            if obs["has_dynamic_dependencies"] and not allow_dynamic_elf:
                unsupported_blockers.append("dynamic loader or dynamic-link dependencies are outside the closed route")
            if obs["has_eh_frame"]:
                boundary_records["unwinding"]["elf_eh_frame_present"] = True

    unproved_internal_functions.sort(key=lambda item: (item["symbol"], item["component"]))
    unresolved_dependencies.sort(key=lambda item: (item["symbol"], item["consumer"]))
    trusted_external_components = [trusted_external_map[k] for k in sorted(trusted_external_map)]

    # 6. Compute fail-closed verdict (never unconditionally proved).
    blocking_reasons = unsupported_blockers + incomplete_blockers
    if unsupported_blockers:
        composition_status = "unsupported"
        outcome = "unsupported"
        applicability = "unsupported"
    elif incomplete_blockers:
        composition_status = "incomplete"
        outcome = "unproved"
        applicability = "conditional"
    else:
        composition_status = "composed"
        outcome = "conditional"
        applicability = "conditional"

    manifest = {
        "abi_configuration": abi.to_dict(),
        "abi_fingerprint": abi.fingerprint(),
        "sysv_abi_check": sysv_check,
        "link_inputs": link_inputs,
        "runtime_identities": runtime_records,
        "external_models": model_records,
        "unresolved_dependencies": unresolved_dependencies,
        "unproved_internal_functions": unproved_internal_functions,
        "trusted_external_components": trusted_external_components,
    }
    manifest_fingerprint = _digest(_encoded(manifest))
    core_payload = {
        "manifest": manifest,
        "boundaries": boundary_records,
        "call_edges": call_edges,
        "elf_observations": elf_record,
        "composition_status": composition_status,
        "outcome": outcome,
        "applicability": applicability,
        "unconditional_proved": False,
        "blocking_reasons": blocking_reasons,
    }
    return {
        "schema_version": SCHEMA_VERSION,
        "kind": REPORT_KIND,
        "outcome": outcome,
        "composition_status": composition_status,
        "applicability": applicability,
        "unconditional_proved": False,
        "blocking_reasons": blocking_reasons,
        "manifest": manifest,
        "manifest_fingerprint": manifest_fingerprint,
        "boundaries": boundary_records,
        "call_edges": call_edges,
        "elf_observations": elf_record,
        "report_fingerprint": _digest(_encoded(core_payload)),
        "implementation": _implementation(),
    }


def assess_abi_linking_boundaries(
    *,
    abi: AbiProfile,
    components: Sequence[LinkedComponent],
    runtime_identities: Sequence[RuntimeIdentity],
    boundaries: Mapping[str, BoundaryClassification],
    external_models: Sequence[ExternalModelSpec] = (),
    trusted_external_declarations: Sequence[TrustedExternalDeclaration] = (),
    executable: Path | None = None,
    require_sysv_abi: bool = False,
    allow_dynamic_elf: bool = False,
    directory: Path | None = None,
) -> dict:
    """Validate ABI composition, trust accounting, and boundary classifications.

    If ``directory`` is provided, writes ``report.json`` after re-verifying
    that no input changed during collection.
    """
    arguments = dict(
        abi=abi,
        components=tuple(components),
        runtime_identities=tuple(runtime_identities),
        boundaries=dict(boundaries),
        external_models=tuple(external_models),
        trusted_external_declarations=tuple(trusted_external_declarations),
        executable=executable,
        require_sysv_abi=require_sysv_abi,
        allow_dynamic_elf=allow_dynamic_elf,
    )
    report = _build_assessment(**arguments)
    if directory is not None:
        out_dir = Path(directory).absolute()
        out_dir.mkdir(parents=True, exist_ok=False)
        recheck = _build_assessment(**arguments)
        if recheck != report:
            raise CompositionError("composition inputs changed during boundary assessment")
        (out_dir / "report.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    return report


def revalidate_boundary_report(
    report: dict,
    *,
    abi: AbiProfile,
    components: Sequence[LinkedComponent],
    runtime_identities: Sequence[RuntimeIdentity],
    boundaries: Mapping[str, BoundaryClassification],
    external_models: Sequence[ExternalModelSpec] = (),
    trusted_external_declarations: Sequence[TrustedExternalDeclaration] = (),
    executable: Path | None = None,
    require_sysv_abi: bool = False,
    allow_dynamic_elf: bool = False,
) -> dict:
    """Deterministically invalidate a saved report if ANY input axis or field changed."""
    if (not isinstance(report, dict)
            or report.get("kind") != REPORT_KIND
            or report.get("schema_version") != SCHEMA_VERSION):
        raise CompositionError("unknown ABI/linking boundary report")

    invalidated_axes = []
    if report.get("outcome") == "proved" or report.get("unconditional_proved") is not False:
        invalidated_axes.append("report_tampering")

    try:
        current = _build_assessment(
            abi=abi,
            components=tuple(components),
            runtime_identities=tuple(runtime_identities),
            boundaries=dict(boundaries),
            external_models=tuple(external_models),
            trusted_external_declarations=tuple(trusted_external_declarations),
            executable=executable,
            require_sysv_abi=require_sysv_abi,
            allow_dynamic_elf=allow_dynamic_elf,
        )
    except AbiMismatchError:
        return {
            "current": False,
            "outcome": "unproved",
            "composition_status": "incomplete",
            "unconditional_proved": False,
            "invalidated_axes": sorted(set(invalidated_axes + ["abi_configuration"])),
            "reason": "ABI configuration or call signature became incompatible",
        }
    except TrustBoundaryError:
        return {
            "current": False,
            "outcome": "unproved",
            "composition_status": "incomplete",
            "unconditional_proved": False,
            "invalidated_axes": sorted(set(invalidated_axes + ["trust_accounting"])),
            "reason": "trust boundary or boundary classification violated",
        }
    except (CompositionError, OSError, ValueError, KeyError, TypeError):
        return {
            "current": False,
            "outcome": "unproved",
            "composition_status": "incomplete",
            "unconditional_proved": False,
            "invalidated_axes": sorted(set(invalidated_axes + ["inputs_unavailable"])),
            "reason": "composition inputs became missing, unreadable, or invalid",
        }

    saved_manifest = report.get("manifest") if isinstance(report.get("manifest"), dict) else {}
    cur_manifest = current["manifest"]

    if report.get("implementation") != current["implementation"]:
        invalidated_axes.append("implementation")
    if (saved_manifest.get("abi_fingerprint") != cur_manifest["abi_fingerprint"]
            or saved_manifest.get("abi_configuration") != cur_manifest["abi_configuration"]
            or saved_manifest.get("sysv_abi_check") != cur_manifest["sysv_abi_check"]):
        invalidated_axes.append("abi_configuration")
    if saved_manifest.get("link_inputs") != cur_manifest["link_inputs"]:
        invalidated_axes.append("link_inputs")
    if saved_manifest.get("runtime_identities") != cur_manifest["runtime_identities"]:
        invalidated_axes.append("runtime_identity")
    if saved_manifest.get("external_models") != cur_manifest["external_models"]:
        invalidated_axes.append("external_models")
    if report.get("elf_observations") != current["elf_observations"]:
        invalidated_axes.append("executable")
    if report.get("boundaries") != current["boundaries"]:
        invalidated_axes.append("boundaries")
    if (saved_manifest.get("unresolved_dependencies") != cur_manifest["unresolved_dependencies"]
            or saved_manifest.get("unproved_internal_functions") != cur_manifest["unproved_internal_functions"]
            or saved_manifest.get("trusted_external_components") != cur_manifest["trusted_external_components"]
            or report.get("call_edges") != current["call_edges"]):
        invalidated_axes.append("trust_accounting")
    if (report.get("outcome") != current["outcome"]
            or report.get("composition_status") != current["composition_status"]
            or report.get("applicability") != current["applicability"]
            or report.get("blocking_reasons") != current["blocking_reasons"]
            or report.get("manifest_fingerprint") != current["manifest_fingerprint"]
            or report.get("report_fingerprint") != current["report_fingerprint"]
            or report != current):
        invalidated_axes.append("report_tampering")

    invalidated_axes = sorted(set(invalidated_axes))
    is_current = not invalidated_axes
    return {
        "current": is_current,
        "outcome": current["outcome"],
        "composition_status": current["composition_status"],
        "unconditional_proved": False,
        "invalidated_axes": invalidated_axes,
        "reason": "boundary assessment and all input axes are current"
                  if is_current else "invalidated axes: " + ", ".join(invalidated_axes),
    }


def normalize_boundary_status_map(
    *,
    unwinding_status: str = "unsupported",
    unwinding_reason: str = "ordinary C++ unwinding is outside the checked boundary",
    allocation_status: str = "conditional",
    allocation_assumptions: tuple[str, ...] = ("pinned runtime allocator and overflow/memory-refusal model",),
    assembly_status: str = "unsupported",
    assembly_reason: str = "user inline assembly has no checked semantic adapter",
    system_status: str = "conditional",
    system_assumptions: tuple[str, ...] = ("pinned Linux x86-64 syscall, loader, and host model",),
) -> dict[str, dict]:
    """Build a JSON-ready normalized 4-category boundary classification dict."""
    items = {
        "unwinding": BoundaryClassification(
            category="unwinding",
            status=unwinding_status,
            treatment="C++ stack unwinding and exception-handling boundary",
            reason=unwinding_reason if unwinding_status == "unsupported" else None,
            assumptions=(unwinding_reason,) if unwinding_status == "conditional" else (),
        ),
        "allocation": BoundaryClassification(
            category="allocation",
            status=allocation_status,
            treatment="dynamic allocation, allocator wrappers, and overflow boundary",
            assumptions=allocation_assumptions if allocation_status == "conditional" else (),
            reason="allocator boundary unsupported" if allocation_status == "unsupported" else None,
        ),
        "assembly": BoundaryClassification(
            category="assembly",
            status=assembly_status,
            treatment="inline assembly and machine-instruction boundary",
            reason=assembly_reason if assembly_status == "unsupported" else None,
            assumptions=(assembly_reason,) if assembly_status == "conditional" else (),
        ),
        "system_interfaces": BoundaryClassification(
            category="system_interfaces",
            status=system_status,
            treatment="operating-system, syscall, and loader interface boundary",
            assumptions=system_assumptions if system_status == "conditional" else (),
            reason="system interfaces unsupported" if system_status == "unsupported" else None,
        ),
    }
    return {
        category: {
            "category": entry.category,
            "status": entry.status,
            "treatment": entry.treatment,
            "model_name": entry.model_name,
            "checked_obligation": entry.checked_obligation,
            "assumptions": list(entry.assumptions),
            "reason": entry.reason,
        }
        for category, entry in items.items()
    }
