"""Compare nested response-file replay with a direct GNU ar invocation."""

import errno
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
    archive = directory / "wrapped.a"
    expected = (directory / "direct.a").read_bytes()
    child = f"<{directory / 'operation'}>"

    def traced(injection=None):
        archive.unlink(missing_ok=True)
        trace = directory / "trace"
        flags = [] if injection is None else ["-e", f"inject={injection}"]
        result = subprocess.run(
            ["strace", "-qq", "-y", "-e", "trace=read,close,memfd_create,execve", *flags,
             "-o", trace, shim, "@outer"],
            cwd=directory, capture_output=True, timeout=10,
        )
        return result, trace.read_text().splitlines()

    result, events = traced()
    result.check_returncode()
    assert archive.read_bytes() == expected
    reads = [line for line in events if line.startswith("read(")]
    ordinal = next(i for i, line in enumerate(reads, 1) if child in line)

    result, events = traced(f"read:error=EINTR:when={ordinal}")
    result.check_returncode()
    assert archive.read_bytes() == expected
    failed, retried, *_ = [line for line in events if line.startswith("read(") and child in line]
    assert "= -1 EINTR " in failed and failed.endswith("(INJECTED)"), events
    assert failed.split(",", 1)[0] == retried.split(",", 1)[0], events

    for injection, syscall_result, diagnostic in (
        ("error=EIO", "= -1 EIO ", f"(os error {errno.EIO})".encode()),
        ("retval=0", "= 0 ", b"input length differs from its contents"),
    ):
        result, events = traced(f"read:{injection}:when={ordinal}")
        assert result.returncode == 1 and not result.stdout, result
        assert b"operation" in result.stderr and diagnostic in result.stderr, result
        failure, = [line for line in events if line.startswith("read(") and child in line]
        assert syscall_result in failure and failure.endswith("(INJECTED)"), events
        descriptor = failure.split(",", 1)[0].removeprefix("read(")
        assert any(line.startswith(f"close({descriptor})") for line in events), events
        assert sum(line.startswith("execve(") for line in events) == 1, events
        assert not any(line.startswith("memfd_create(") for line in events), events
        assert not archive.exists()


with tempfile.TemporaryDirectory() as scratch:
    check(Path(scratch), *sys.argv[1:])
