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

__all__ = ["extract_lifetime", "execute"]
