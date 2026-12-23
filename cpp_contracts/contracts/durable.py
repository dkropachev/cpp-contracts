"""Explicit annotation consumers for a validated complete durable inventory.

These use the original scaffold/lint and full original-TU native receipt replay.
Their compact working index does not replace the retained logical inventory.
"""

from cpp_contracts.inventory.durable import open_inventory
from .sidecars import lint, scaffold


def scaffold_durable(directory, *, library=None):
    with open_inventory(directory) as stored, stored.consumer_report() as report:
        return scaffold(report, library=library)


def lint_durable(directory, *, library=None):
    with open_inventory(directory) as stored, stored.consumer_report() as report:
        return lint(report, library=library)
