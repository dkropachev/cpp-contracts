"""Inspectable verification IR extracted from canonical C++ source identities."""

from .extract import extract_ir, current_implementation
from .native import capture_native_ast
from .native_lifecycle import (NativeLifecycleDefinition, capture_lifecycle_definitions,
                               validate_lifecycle_descriptor, validate_lifecycle_capture_receipt)
from .native_builtins import (NativeBuiltinCall, capture_builtin_calls, validate_builtin_call_descriptor,
                              validate_builtin_capture_receipt, producer_identity as builtin_producer_identity)
from .schema import IRError, SCHEMA_VERSION, SEMANTICS, validate, validate_type, validate_node_descriptors

__all__ = ["extract_ir", "current_implementation", "capture_native_ast", "NativeLifecycleDefinition", "capture_lifecycle_definitions",
           "validate_lifecycle_descriptor", "validate_lifecycle_capture_receipt", "NativeBuiltinCall", "capture_builtin_calls",
           "validate_builtin_call_descriptor", "validate_builtin_capture_receipt", "builtin_producer_identity",
           "IRError", "SCHEMA_VERSION", "SEMANTICS", "validate", "validate_type", "validate_node_descriptors"]
