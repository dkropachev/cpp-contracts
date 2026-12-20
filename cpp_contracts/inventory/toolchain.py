"""Resolved on-disk tool identities; runtime dependency closure is separate."""

import hashlib
import os
from pathlib import Path
import shutil


def file_identity(filename):
    path = Path(filename).resolve(strict=True)
    with path.open("rb") as stream:
        checksum = hashlib.file_digest(stream, "sha256").hexdigest()
    return {"path": str(path), "sha256": checksum}


def driver_identity(compiler=None):
    """Resolve CLANGXX/default PATH selection and hash the actual driver file.

    The receipt identifies this file, not its interpreter, dynamically loaded
    libraries, resource files or plugins. Callers must verify it again at the
    boundary where they use the driver. No identity is cached across calls.
    """
    selected = compiler or os.environ.get("CLANGXX", "clang++")
    executable = shutil.which(selected)
    if executable is None:
        raise OSError(f"Clang driver executable unavailable: {selected}")
    return file_identity(executable)
