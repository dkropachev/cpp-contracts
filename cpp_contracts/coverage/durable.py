"""Backlog policy over explicit complete durable inventory access."""

from cpp_contracts.inventory.durable import open_inventory
from .policy import bootstrap, check


def bootstrap_durable(directory, synchronization, *, library=None):
    with open_inventory(directory) as stored, stored.consumer_report() as report:
        return bootstrap(report, synchronization, library=library)


def check_durable(directory, baseline, *, library=None):
    with open_inventory(directory) as stored, stored.consumer_report() as report:
        return check(report, baseline, library=library)
