"""Cargo + pinned rustc_driver frontend for Rust inline contracts and scalar MIR (#46)."""

from .contracts import (
    METADATA_PREFIX,
    SUPPORTED_METADATA_SCHEMA,
    RustContractError,
    decode_contract_metadata,
    parse_rust_contract_expr,
    typecheck_rust_contract,
)
from .extract import (
    PINNED_NIGHTLY,
    RUST_FRONTEND_VERSION,
    RustExtractionError,
    ensure_driver_built,
    extract_rust_shared_input,
    rust_frontend_identity,
)

__all__ = [
    "METADATA_PREFIX",
    "PINNED_NIGHTLY",
    "RUST_FRONTEND_VERSION",
    "SUPPORTED_METADATA_SCHEMA",
    "RustContractError",
    "RustExtractionError",
    "decode_contract_metadata",
    "ensure_driver_built",
    "extract_rust_shared_input",
    "parse_rust_contract_expr",
    "rust_frontend_identity",
    "typecheck_rust_contract",
]
