"""Exercise the linked libc lookup through the public supervised command."""

import errno
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile


def check(gnu, musl, shell, directory):
    first = directory / "first"
    second = directory / "second"
    first.mkdir()
    second.mkdir()
    candidate = second / "vendor"
    candidate.write_text(f"#!{shell}\nexit 23\n")
    candidate.chmod(0o755)
    denied = first / "vendor"
    denied.touch()

    def lookup(probe, name, path, trace=False):
        command = [probe, "supervised-lookup", name, directory, "payload"]
        if trace:
            log = directory / "execve.log"
            command[:0] = [
                shutil.which("strace"), "-f", "-qq", "-s", "4096",
                "-e", "trace=execve", "-o", log,
            ]
        output = subprocess.check_output(
            command, env={"PATH": path}, text=True, timeout=10
        ).strip()
        return (output, log.read_text()) if trace else output

    for probe in (gnu, musl):
        assert lookup(probe, "vendor", f"{first}:{second}") == f"wait {23 << 8}"
        assert lookup(probe, "vendor", f"{first}:{second / 'missing'}") == f"launch {errno.EACCES}"
        assert lookup(probe, "vendor", f"{denied}:{second}") == f"wait {23 << 8}"
        assert lookup(probe, "vendor", f"{first}:") == f"launch {errno.EACCES}"
        assert lookup(probe, "./second/vendor", str(first)) == f"wait {23 << 8}"
        assert lookup(probe, "", str(second)) == f"launch {errno.ENOENT}"

    candidate.rename(directory / "vendor")
    for probe in (gnu, musl):
        assert lookup(probe, "vendor", f"{first}:") == f"wait {23 << 8}"

    candidate.write_text('[ "$1" = payload ] && exit 31\nexit 32\n')
    candidate.chmod(0o755)
    for probe in (gnu, musl):
        result, trace = lookup(probe, "vendor", str(second), trace=True)
        assert f'execve("{candidate}", ["vendor", "payload"],' in trace, trace
        if probe == gnu:
            assert f'execve("/bin/sh", ["/bin/sh", "{candidate}", "payload"],' in trace, trace
            expected = f"wait {31 << 8}" if Path("/bin/sh").exists() else f"launch {errno.ENOENT}"
        else:
            assert 'execve("/bin/sh",' not in trace, trace
            expected = f"launch {errno.ENOEXEC}"
        assert result == expected, (result, trace)

    (second / "probe-env").touch()
    for probe in (gnu, musl):
        result = subprocess.run(
            [probe, "in-place-environment", second], env={"PATH": str(first), "LC_ALL": "C"},
            capture_output=True, check=True, timeout=10,
        )
        assert f"os error {errno.EACCES}".encode() in result.stderr, result.stderr


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as scratch:
        check(*sys.argv[1:], Path(scratch))
