"""Compare the Unix config shim's preprocessor output with real Clang."""

import shutil
import subprocess
import sys
import tempfile
from pathlib import Path


def check(directory, wrapper, clang):
    shim = directory / "clang"
    shutil.copy(wrapper, shim)
    (directory / ".clang-wrapped").symlink_to(clang)

    root = directory / "config tree"
    nested = root / "nested"
    nested.mkdir(parents=True)
    (root / "root.cfg").write_bytes(
        b"-include '<CFGDIR>/root header.h'\n@nested/edit.cfg\n"
    )
    (root / "root header.h").write_bytes(b"#define ROOT_HEADER root\n")
    (nested / "nested header.h").write_bytes(b"#define CHILD_HEADER child\n")
    (nested / "unchanged.cfg").write_bytes(b"'-DKEPT=two + words'\n")
    config = nested / "edit.cfg"
    prefix = b"# Nested config\n@unchanged.cfg\n-include '<CFGDIR>/nested header.h'\n-DWRAPPER_DEMO="
    config.write_bytes(prefix + b"0\n")
    source = b"WRAPPER_DEMO ROOT_HEADER CHILD_HEADER KEPT TOP_LEVEL\n"

    def run(driver, *extra):
        return subprocess.run(
            [
                driver,
                "--no-default-config",
                "--config=./config tree/root.cfg",
                "-DTOP_LEVEL=argv",
                "-E",
                "-P",
                "-x",
                "c",
                "-",
                *extra,
            ],
            cwd=directory,
            input=source,
            capture_output=True,
            check=False,
        )

    def output(driver):
        result = run(driver)
        result.check_returncode()
        assert not result.stderr, result.stderr
        return result.stdout

    original = output(clang)
    assert original.split() == b"0 root child two + words argv".split(), original
    wrapped = output(shim)
    assert config.read_bytes() == prefix + b"0\n"
    # Use the same config path for the independent vendor oracle.
    config.write_bytes(prefix + b"1\n")
    expected = output(clang)
    assert expected.split() == b"1 root child two + words argv".split(), expected
    assert wrapped == expected
    assert output(shim) == expected  # No edit requested.

    # Clang accepts backslash-newline. The example rejects it during inspection.
    config.write_bytes(prefix + b"\\\n0\n")
    assert output(clang) == original
    destination = directory / "unsupported.i"
    rejected = run(shim, "-o", destination)
    assert rejected.returncode == 1, rejected
    assert b"unsupported Clang config syntax" in rejected.stderr, rejected.stderr
    assert not destination.exists()


with tempfile.TemporaryDirectory() as scratch:
    check(Path(scratch), *sys.argv[1:])
