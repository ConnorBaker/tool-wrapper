"""Check recursive removal's cleanup edges in the pinned Linux std MIR."""

import re
import runpy
import sys
from pathlib import Path

mir, shared, strategy = sys.argv[1:]
rules = runpy.run_path(shared)
Body, DROP, EDGE, RETURN, unique, successors = (
    rules[name] for name in ("Body", "DROP", "EDGE", "RETURN", "unique", "successors")
)
SIGNATURE = r"^fn remove_dir_impl::remove_dir_all_recursive\("


def body(source):
    declaration = unique(re.findall(SIGNATURE + r".*$", source, re.M), "recursive function")
    # Treat projected switch operands as unknown. The shared walker must
    # consider every successor and can still track the local drop flags.
    assert "_999999" not in source
    source = re.sub(r"switchInt\((copy|move) \(.+\)\) -> ", "switchInt(copy _999999) -> ", source)
    return Body([(declaration, source)], SIGNATURE)


def owners(frame):
    iterator = unique(re.findall(r"debug iter => (_\d+);", frame.body), "iterator")
    child = unique(
        (place for place in re.findall(r"debug child => (_\d+);", frame.body)
         if f"let {place}: sys::fs::unix::DirEntry;" in frame.body),
        "initialized entry",
    )
    return iterator, child


def check(source, strategy):
    frame = body(source)
    iterator, child = owners(frame)

    def cleanup(start, expected):
        exit = frame.blocks[start][1][-1]
        branch = re.search(EDGE, exit)
        if strategy == "abort":
            assert branch and branch[2] == "unreachable", exit
            return
        assert branch and branch[1], ("missing recursive cleanup edge", exit)
        states = tuple(frame.at(start))
        assert states, ("unreachable cleanup source", exit)
        for flags in states:
            frame.check_cleanup(branch[1], flags, expected)

    recursions = [
        block for block, (is_cleanup, lines) in frame.blocks.items()
        if not is_cleanup and " = remove_dir_impl::remove_dir_all_recursive(" in lines[-1]
    ]
    assert len(recursions) == 2, recursions
    for call in recursions:
        cleanup(call, (child, iterator))

    drops = [
        block for block, (is_cleanup, lines) in frame.blocks.items()
        if not is_cleanup and (drop := re.match(DROP, lines[-1])) and drop[1] == iterator
    ]
    assert len(drops) == 2, drops
    for drop in drops:
        cleanup(drop, ())

    rmdir = frame.call(r" = unlinkat\(.*const libc::AT_REMOVEDIR\)")
    reaches_rmdir = 0
    for drop in drops:
        block = re.search(RETURN, frame.blocks[drop][1][-1])[1]
        seen = set()
        while True:
            assert block not in seen, ("normal drop cycles", drop)
            seen.add(block)
            is_cleanup, lines = frame.blocks[block]
            assert not is_cleanup, block
            if block == rmdir:
                reaches_rmdir += 1
                break
            if lines[-1] == "return;":
                break
            block = unique(successors(lines[-1], {}), ("normal drop successor", block))
    assert reaches_rmdir == 1, reaches_rmdir


source = Path(mir).read_text()
check(source, strategy)
if strategy == "unwind":
    iterator, _ = owners(body(source))
    failed_ancestor = unique(
        re.findall(rf"drop\({iterator}\) -> \[return: (bb\d+), unwind terminate\(cleanup\)\];", source),
        "ancestor retirement",
    )
    changed = f"drop({iterator}) -> [return: {failed_ancestor}, unwind: {failed_ancestor}];"
    mutant = source.replace(
        f"drop({iterator}) -> [return: {failed_ancestor}, unwind terminate(cleanup)];",
        changed,
    )
    assert mutant != source
    try:
        check(mutant, strategy)
    except AssertionError as error:
        assert error.args and error.args[0] == (body(source).name, changed), error
    else:
        raise AssertionError("a second destructor panic could resume cleanup")
    print("unwind: entry then iterator, no rmdir on cleanup, second panic rejected")
else:
    assert strategy == "abort"
    print("abort: recursive and initiating retirement edges cannot unwind")
