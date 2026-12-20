"""Opt-in actual-C++ ownership, record lifetime and cleanup extension."""


def extract_lifetime(*arguments, **options):
    from cpp_contracts.ir import extract_ir
    from . import schema
    from .lower import LifetimeLowerer
    class Extension:
        Lowerer = LifetimeLowerer
        semantics = schema.SEMANTICS
        schema_version = schema.SCHEMA_VERSION
        implementation_identity = staticmethod(schema.implementation_identity)
        validate = staticmethod(schema.validate)
    return extract_ir(*arguments, extension=Extension, **options)


from .execute import execute

__all__ = ["extract_lifetime", "execute"]
