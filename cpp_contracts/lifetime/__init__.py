"""Opt-in actual-C++ ownership, record lifetime and cleanup extension."""


def extension(*, builtin_targets=(), builtin_receipts=None):
    from . import schema
    from .lower import LifetimeLowerer
    class Extension:
        Lowerer = LifetimeLowerer
        semantics = schema.SEMANTICS
        schema_version = schema.SCHEMA_VERSION
        implementation_identity = staticmethod(schema.implementation_identity)
        validate = staticmethod(schema.validate)
    from .builtin import configure_extension
    return configure_extension(Extension,builtin_targets,builtin_receipts)


def current_implementation(*, selected_definitions=(), native_lifecycle_owners=(), builtin_targets=()):
    # Use the core's combination algorithm, so core changes cannot be omitted.
    from cpp_contracts.ir import current_implementation as core_implementation
    return core_implementation(extension=extension(builtin_targets=builtin_targets), selected_definitions=selected_definitions, native_lifecycle_owners=native_lifecycle_owners)


def extract_lifetime(*arguments, builtin_targets=(), builtin_receipts=None, **options):
    from cpp_contracts.ir import extract_ir
    if builtin_targets and (type(builtin_receipts)is not list or builtin_receipts):
        raise ValueError('builtin extraction requires an explicit initially empty receipt list')
    return extract_ir(*arguments, extension=extension(builtin_targets=builtin_targets,builtin_receipts=builtin_receipts), **options)


from .execute import execute
from .templates import (
    capture_specialization_receipt,
    capture_template_specializations,
    build_specialization_receipt,
    validate_specialization_receipt,
)
from .subobjects import capture_subobject_layout
from .intrusive import capture_intrusive_ownership
from .dispatch import (
    build_virtual_contract,
    build_callback_contract,
    validate_dispatch_contract,
    assess_dispatch_obligations,
    capture_dispatch_sites,
)
from .unwinding import (
    extract_unwinding_graph,
    validate_unwinding_graph,
    check_unwinding_obligations,
    capture_exception_boundaries,
)

__all__ = [
    "extract_lifetime",
    "execute",
    "capture_specialization_receipt",
    "capture_template_specializations",
    "build_specialization_receipt",
    "validate_specialization_receipt",
    "capture_subobject_layout",
    "capture_intrusive_ownership",
    "build_virtual_contract",
    "build_callback_contract",
    "validate_dispatch_contract",
    "assess_dispatch_obligations",
    "capture_dispatch_sites",
    "extract_unwinding_graph",
    "validate_unwinding_graph",
    "check_unwinding_obligations",
    "capture_exception_boundaries",
]
