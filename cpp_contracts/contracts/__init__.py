"""Source-linked adjacent typed comment contracts; annotation checks are not proofs."""

from .expressions import ExpressionError, parse_expression
from .sidecars import ContractError, lint, scaffold

__all__ = ["ContractError", "ExpressionError", "lint", "parse_expression", "scaffold"]
