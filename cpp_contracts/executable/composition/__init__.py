"""Capture ABI/link/runtime inputs and validate explicit composition boundaries."""

from .boundaries import (
    AbiMismatchError,
    AbiProfile,
    AbiType,
    BoundaryClassification,
    CallSignature,
    DefinedSymbol,
    ExternalModelSpec,
    F64_TYPE,
    I32_TYPE,
    I64_TYPE,
    ImportedSymbol,
    LINUX_X86_64_SYSV_ABI,
    LINUX_X86_64_SYSV_NO_RED_ZONE_ABI,
    LinkedComponent,
    PTR_TYPE,
    RATTLE_X86_64_LINUX_ABI,
    REQUIRED_BOUNDARY_CATEGORIES,
    RuntimeIdentity,
    STRUCT_16_INT_TYPE,
    STRUCT_24_MEM_TYPE,
    TrustBoundaryError,
    TrustedExternalDeclaration,
    U8_TYPE,
    U32_TYPE,
    U64_TYPE,
    VOID_TYPE,
    abi_profile_from_selected,
    assess_abi_linking_boundaries,
    default_closed_boundaries,
    lower_call_signature,
    normalize_boundary_status_map,
    revalidate_boundary_report,
    validate_sysv_abi,
)
from .capture import CompositionError, LinkInput, capture_composition, revalidate
from .elf import inspect_elf_boundaries
from .evidence import compose_selected_evidence, revalidate_composed
from .literal import prepare_literal_composition, revalidate_literal_composition
from .interfaces import prepare_interface_composition, revalidate_interface_composition
from .selected import SelectedAbi, prepare_selected_composition, revalidate_selected

__all__ = [
    "CompositionError", "LinkInput", "capture_composition", "revalidate",
    "SelectedAbi", "prepare_selected_composition", "revalidate_selected",
    "compose_selected_evidence", "revalidate_composed",
    "prepare_literal_composition", "revalidate_literal_composition",
    "prepare_interface_composition", "revalidate_interface_composition",
    "inspect_elf_boundaries",
    "AbiMismatchError", "TrustBoundaryError",
    "AbiProfile", "AbiType", "CallSignature",
    "DefinedSymbol", "ImportedSymbol", "LinkedComponent",
    "RuntimeIdentity", "ExternalModelSpec", "TrustedExternalDeclaration",
    "BoundaryClassification", "REQUIRED_BOUNDARY_CATEGORIES",
    "LINUX_X86_64_SYSV_ABI", "LINUX_X86_64_SYSV_NO_RED_ZONE_ABI", "RATTLE_X86_64_LINUX_ABI",
    "VOID_TYPE", "U8_TYPE", "U32_TYPE", "I32_TYPE", "U64_TYPE", "I64_TYPE",
    "PTR_TYPE", "F64_TYPE", "STRUCT_16_INT_TYPE", "STRUCT_24_MEM_TYPE",
    "abi_profile_from_selected", "validate_sysv_abi", "lower_call_signature",
    "default_closed_boundaries", "normalize_boundary_status_map",
    "assess_abi_linking_boundaries", "revalidate_boundary_report",
]
