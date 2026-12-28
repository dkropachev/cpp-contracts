"""Inputs to the Scylla proof engines. The worker selects both checkouts."""

import json
import os
from pathlib import Path
import subprocess

ADAPTERS = Path(__file__).resolve().parent
ROOT = Path(os.environ["SCYLLA_DRIVER"]).resolve(strict=True)
HERE = ROOT / "contracts"


def proof_input(name):
    return (ADAPTERS if str(name).endswith(".py") else HERE) / name


def native(command, *args, data=None):
    result = subprocess.run(
        [os.environ["CONTRACTS_SCYLLA"], "scylla", command, "--root", ROOT, *args],
        text=True, input=json.dumps(data) if data is not None else None,
        stdout=subprocess.PIPE, stderr=subprocess.PIPE,
    )
    if result.returncode:
        raise ValueError(result.stderr.strip())
    return json.loads(result.stdout)
