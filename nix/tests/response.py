"""Compare nested response-file replay with a direct GNU ar invocation."""

import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path


def check(directory, wrapper, ar):
    shim = directory / "ar"
    shutil.copy(wrapper, shim)
    (directory / ".ar-wrapped").symlink_to(ar)
    members = [b"member one", b'quote"slash\\', b"raw-\xc3\xa9"]
    for i, name in enumerate(members):
        path = directory / os.fsdecode(name)
        path.write_bytes(bytes([i]))
        os.utime(path, (42, 42))
    subprocess.run([ar, "crD", "direct.a", *members], cwd=directory, check=True)

    # The nested edit stages both the operation file and its parent. GNU ar
    # must resolve their inherited descriptors and decode the untouched names.
    (directory / "operation").write_bytes(b"crU\n")
    (directory / "outer").write_bytes(
        b'@operation "wrapped.a" "member one" quote\\"slash\\\\ raw-\xc3\xa9\n'
    )
    subprocess.run([shim, "@outer"], cwd=directory, check=True)
    assert (directory / "wrapped.a").read_bytes() == (directory / "direct.a").read_bytes()


with tempfile.TemporaryDirectory() as scratch:
    check(Path(scratch), *sys.argv[1:])
