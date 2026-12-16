"""Compare the raw environment of the packaged shim and its vendor."""

import ctypes
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile


RAW = [b"Z=first", b"bare", b"A=\xff", b"Z=second", b"", b"=empty-name", b"Z=first"]


def exec_raw(wrapper, entries, words=(b"env", b"-0")):
    argv = (ctypes.c_char_p * (len(words) + 1))(*words, None)
    envp = (ctypes.c_char_p * (len(entries) + 1))(*entries, None)
    libc = ctypes.CDLL(None, use_errno=True)
    libc.execve.argtypes = (ctypes.c_char_p, ctypes.POINTER(ctypes.c_char_p), ctypes.POINTER(ctypes.c_char_p))
    libc.execve(os.fsencode(wrapper), argv, envp)
    errno = ctypes.get_errno()
    raise OSError(errno, os.strerror(errno), wrapper)


if __name__ == "__main__":
    mode, *args = sys.argv[1:]
    if mode in ("raw", "empty"):
        exec_raw(args[0], RAW if mode == "raw" else [])
    elif mode == "supervised":
        probe, directory, case = args
        entries = [b"Z=first", b"bare", b"A=old", b"Z=duplicate", b"A=\xff", b"=odd=value", b"=malformed"]
        exec_raw(probe, entries, (os.fsencode(probe), b"supervised-environment",
                                  os.fsencode(directory), os.fsencode(case)))
    else:
        assert mode == "check", mode
        shim, vendor, probe = args
        with tempfile.TemporaryDirectory() as tmp:
            wrapper = Path(tmp) / "tool"
            shutil.copyfile(shim, wrapper)
            wrapper.chmod(0o755)
            (Path(tmp) / ".tool-wrapped").symlink_to(vendor)
            for case, entries in [("raw", RAW), ("empty", [])]:
                output = subprocess.check_output([sys.executable, __file__, case, wrapper], timeout=10)
                assert output == b"".join(entry + b"\0" for entry in entries), (case, output)
            subdir = Path(tmp) / "child"
            subdir.mkdir()
            (subdir / "probe").symlink_to(probe)
            inherited = b"Z=first\0bare\0A=old\0Z=duplicate\0A=\xff\0=odd=value\0=malformed\0"
            for case, expected in [
                ("inherit", inherited),
                ("replace", b"=odd=value\0A=\xff\0B=set\0"),
                ("clear", b""),
                ("bad-env", b""),
                ("sticky-cwd", b""),
                ("missing-cwd", b""),
                ("hook-error", b""),
            ]:
                output = subprocess.check_output(
                    [sys.executable, __file__, "supervised", probe, subdir, case], timeout=10
                )
                assert output == expected, (case, output)
