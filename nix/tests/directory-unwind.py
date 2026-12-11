"""Compare actual nested libc release and namespace observations to the panic law."""

import os
import signal
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory


def run(binary, faults, expected, survivors, result, panics=0):
    with TemporaryDirectory() as tmp:
        root = Path(tmp) / "root"
        leaf = root / "middle" / "leaf"
        leaf.mkdir(parents=True)
        (leaf / "payload").touch()
        env = dict(os.environ, **faults)
        done = subprocess.run(
            [binary, root], env=env, capture_output=True, text=True, check=False
        )
        events = done.stderr.splitlines()
        effects = [event for event in events if event.startswith(("unlink ", "rmdir ", "closed "))]
        assert effects == expected.split(", "), (faults, done, effects)
        actual = sorted(
            str(path.relative_to(root.parent)) for path in root.parent.rglob("*")
        )
        assert actual == survivors, (faults, actual)
        if result == "abort":
            assert done.returncode == -signal.SIGABRT and done.stdout == "", done
        else:
            assert done.returncode == 0 and done.stdout == result + "\n", done
        diagnostics = [line for line in events if "unexpected error during closedir" in line]
        assert len(diagnostics) == panics and all("code: 5" in line for line in diagnostics), done


def check(unwind, abort):
    all_dirs = ["root", "root/middle", "root/middle/leaf"]
    full = "unlink payload, closed leaf, rmdir leaf, closed middle, rmdir middle, closed root, rmdir root"
    run(unwind, {}, full, [], "returned success")
    run(unwind, {"INTERRUPT_CLOSE": "leaf"}, full, [], "returned success")
    cleanup = "unlink payload, closed leaf, closed middle, closed root"
    run(unwind, {"FAIL_FIRST": "leaf"}, cleanup, all_dirs, "caught panic", 1)
    run(
        unwind, {"FAIL_FIRST": "middle"},
        "unlink payload, closed leaf, rmdir leaf, closed middle, closed root",
        all_dirs[:2], "caught panic", 1,
    )
    run(
        unwind, {"FAIL_UNLINK": "1"},
        cleanup, all_dirs + ["root/middle/leaf/payload"], "returned errno 13",
    )
    run(
        unwind, {"FAIL_UNLINK": "1", "FAIL_FIRST": "leaf"},
        cleanup, all_dirs + ["root/middle/leaf/payload"], "caught panic", 1,
    )
    run(
        unwind, {"FAIL_FIRST": "leaf", "FAIL_SECOND": "middle"},
        "unlink payload, closed leaf, closed middle", all_dirs, "abort", 2,
    )
    run(
        abort, {"FAIL_FIRST": "leaf"},
        "unlink payload, closed leaf", all_dirs, "abort", 1,
    )
    print("native recursive removal retains the exact namespace prefix and close order")


check(*sys.argv[1:])
