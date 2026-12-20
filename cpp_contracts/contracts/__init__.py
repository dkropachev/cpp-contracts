"""Source-linked adjacent typed comment contracts; annotation checks are not proofs."""

from .expressions import ExpressionError, parse_expression
from .sidecars import ContractError, lint, scaffold
from .source import SourceError, canonical_record_identity

__all__ = ["ContractError", "ExpressionError", "SourceError", "canonical_record_identity", "lint", "parse_expression", "scaffold"]
