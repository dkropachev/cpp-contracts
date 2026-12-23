"""Complete JSON strategy receipt comparisons, never proof/freshness verdicts.

Keep ordinary in-process identity equality around every actual verification.
"""
import json
from pathlib import Path


def require_same_strategy_receipt(identity, receipt_file):
    """Compare every serialized identity field, including nested tuples.

    Installed identities use tuples; JSON arrays load as lists. Normalize only
    this representation boundary, without dropping fields or mutating identity.
    """
    current = json.dumps(identity, sort_keys=True, allow_nan=False)
    retained = json.loads(Path(receipt_file).read_text())
    if current != json.dumps(retained, sort_keys=True, allow_nan=False):
        raise ValueError("complete serialized strategy identity differs from retained receipt")
