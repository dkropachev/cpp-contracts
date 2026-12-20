"""Opt-in actual-C++ ownership, record lifetime and cleanup extension."""


def extension():
    from . import schema
    from .lower import LifetimeLowerer
    class Extension:
        Lowerer = LifetimeLowerer
        semantics = schema.SEMANTICS
        schema_version = schema.SCHEMA_VERSION
        implementation_identity = staticmethod(schema.implementation_identity)
        validate = staticmethod(schema.validate)
    return Extension


def current_implementation(*, selected_definitions=(), native_lifecycle_owners=()):
    # Use the core's combination algorithm, so core changes cannot be omitted.
    from cpp_contracts.ir import current_implementation as core_implementation
    return core_implementation(extension=extension(), selected_definitions=selected_definitions, native_lifecycle_owners=native_lifecycle_owners)


def extract_lifetime(*arguments, **options):
    from cpp_contracts.ir import extract_ir
    return extract_ir(*arguments, extension=extension(), **options)


from .execute import execute

__all__ = ["extract_lifetime", "execute"]
