"""Check the public output examples against the Linux effects of their actual editors."""

import errno
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile


ARCHIVE = b"!<arch>\nmember/         123         12    12    100644  0         `\n"
FIELD = b"0           0     0     "
EDITED = ARCHIVE[:24] + FIELD + ARCHIVE[48:]


def check(root, shim, status=0, inject=None, error=errno.EIO):
    destination = root / "output"
    destination.write_bytes(b"previous")
    original = destination.stat()
    publish = shim.name == "cp"
    args = ["input", "output"] if publish else ["crU", "output", "input"]
    observer = ["strace", "-qq", "-y", "-s", "4096", "-e",
                "trace=wait4,fcntl,pwrite64,fsync,fdatasync,/^rename", "-o", root / "trace"]
    if inject:
        observer += ["-e", f"inject={inject}:error={errno.errorcode[error]}"]
    result = subprocess.run([*observer, shim, *args], cwd=root, capture_output=True, text=True,
                            env={**os.environ, "PRODUCER_EXIT": str(status)}, timeout=10)
    assert result.returncode == (1 if inject else status), result
    if inject:
        assert f"(os error {error})" in result.stderr, result.stderr
    name, dev, ino, child = result.stdout.strip().rsplit(" ", 3)
    produced = Path(name)
    if publish:
        assert produced.parent.parent == root and produced.name == destination.name, produced
        assert not produced.parent.exists()
    else:
        assert produced == destination, produced

    trace = (root / "trace").read_text().splitlines()
    reap, = [i for i, line in enumerate(trace)
             if line.startswith(f"wait4({child}, ") and line.endswith(f" = {child}")]
    effects = [(i, line) for i, line in enumerate(trace)
               if line.startswith(("pwrite64(", "fsync(", "fdatasync(", "rename"))]
    prep_error = inject and inject.startswith("fcntl:")
    edit_called = not (status or prep_error)
    write_error = inject == "pwrite64"
    expected = ["pwrite64"] if edit_called else []
    if publish and edit_called and not write_error:
        expected += ["fsync"] if inject == "fsync" else ["fsync", "rename"]
    assert ["rename" if s.startswith("rename") else s.split("(", 1)[0] for _, s in effects] == expected, effects
    if prep_error:
        query, = [line for line in trace if f"<{produced}>, F_GETFL)" in line]
        assert " = -1 EIO " in query, query
    if status:
        assert not any(f"<{produced}>, F_GETFL)" in line for line in trace), trace
    if edit_called:
        i, write = effects[0]
        assert i > reap and f'<{produced}>, "{FIELD.decode()}", 24, 24)' in write, write
        if write_error:
            assert " = -1 EIO " in write, write
        else:
            assert write.endswith(" = 24"), write
        if publish and not write_error:
            fd = write.split("(", 1)[1].split(",", 1)[0]
            assert effects[1][1].startswith(f"fsync({fd})"), effects
            if len(effects) == 3:
                assert effects[1][1].endswith(" = 0"), effects
                assert re.findall(r'"([^"]*)"', effects[2][1]) == [name, str(destination)], effects
            if inject:
                assert f" = -1 {errno.errorcode[error]} " in effects[-1][1], effects

    if publish and (inject or status):
        assert os.path.samestat(original, destination.stat()) and destination.read_bytes() == b"previous"
    elif write_error:
        assert not destination.exists()
    else:
        info = destination.stat()
        assert (info.st_dev, info.st_ino) == (int(dev), int(ino))
        assert destination.read_bytes() == (EDITED if edit_called else ARCHIVE)
    # strace fault ordinals include the startup F_GETFD calls on standard streams.
    if not (inject or status):
        target = next(i for i, line in enumerate(trace) if f"<{produced}>, F_GETFL)" in line)
        ordinal = sum(line.startswith("fcntl(") for line in trace[:target + 1])
        return ordinal, effects[-1][1].split("(", 1)[0] if publish else None


with tempfile.TemporaryDirectory() as scratch:
    root = Path(scratch).resolve()
    (root / "input").write_bytes(ARCHIVE)
    for wrapper, binary in zip(["ar", "cp"], sys.argv[1:], strict=True):
        shim = root / wrapper
        shutil.copy(binary, shim)
        # Both example command forms pass the output at argv[2]. Report the
        # inode actually written before the supervisor has a chance to edit it.
        vendor = root / f".{wrapper}-wrapped"
        vendor.write_text(f"#!{sys.executable}\n" + """
import os, sys
from pathlib import Path
output = Path(sys.argv[2]).resolve()
with output.open("wb") as file:
    file.write(Path("input").read_bytes())
    info = os.fstat(file.fileno())
print(output, info.st_dev, info.st_ino, os.getpid())
sys.exit(int(os.environ["PRODUCER_EXIT"]))
""")
        vendor.chmod(0o755)
        ordinal, rename_call = check(root, shim)
        check(root, shim, status=23)
        check(root, shim, inject=f"fcntl:when={ordinal}")
        check(root, shim, inject="pwrite64")
        if wrapper == "cp":
            check(root, shim, inject="fsync")
            check(root, shim, inject=rename_call, error=errno.EXDEV)
