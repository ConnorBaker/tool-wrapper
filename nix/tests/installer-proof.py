"""Check the installed Bash command graph over all abstract filesystem histories."""

from collections.abc import Iterator
from dataclasses import dataclass, replace
from pathlib import Path
import sys
from typing import NamedTuple


class Step(NamedTuple):
    effect: str
    cleanup: str | None = None
    propagate: bool = False


def flow(source: str) -> list[Step]:
    # Only the interpreted, single-function Bash subset may enter this proof.
    # Quoting, command substitution, pathname derivation and command operands
    # are part of the grammar, preserving their meaning for arbitrary bytes.
    lines = iter(s for line in source.split("\n") if (s := line.strip(" \t")) and not s.startswith("#"))
    prefix = r'''installAdjacentWrapper() {
local program=$1 wrapper=$2
[[ $program == */* ]] || program=./$program
local directory=${program%/*} name=${program##*/}
local vendor="$directory/.$name-wrapped" staged
if [[ ! -f "$program" || ! -x "$program" || ! -f "$wrapper" || ! -x "$wrapper" ]]; then
printf 'installAdjacentWrapper: expected executables at %s and %s\n' "$program" "$wrapper" >&2
return 1
fi
if [[ -e "$vendor" || -L "$vendor" ]]; then
printf 'installAdjacentWrapper: %s already exists\n' "$vendor" >&2
return 1
fi
[[ $wrapper != - ]] || wrapper=./-'''
    assert all(next(lines) == line for line in prefix.split("\n")), "unsupported preflight"
    effects = {
        'staged=$(mktemp -- "$directory/.tool-wrapper.XXXXXXXX")': "allocate",
        '[[ $staged == "$directory/.tool-wrapper."???????? ]]': "validate-stage",
        'install -T -- "$wrapper" "$staged"': "copy",
        'cmp -s -- "$wrapper" "$staged"': "compare",
        'sync -- "$staged"': "sync-file",
        'ln -PT -- "$staged" "$vendor"': "reserve",
        'unlink -- "$staged"': "release-private",
        'sync -- "${directory:-/}"': "sync-directory",
        'mv -T --exchange --no-copy -- "$vendor" "$program"': "exchange",
    }
    cleanups = {'rm -f -- "$staged" || :': "remove-staged", 'rm -f -- "$vendor" || :': "remove-hidden"}
    steps = []
    for line in lines:
        if line.startswith("if ! "):
            while line.endswith(" ||"):
                line += " " + next(lines)
            assert line.endswith("; then")
            cleanup = cleanups[next(lines)]
            assert next(lines) == "return 1" and next(lines) == "fi"
            steps.extend(Step(effects[test], cleanup) for test in line[5:-6].split(" || ! "))
        elif " || return" in line:
            command, status = line.split(" || return")
            assert status in ("", " 1")
            steps.append(Step(effects[command], propagate=status == ""))
        else:
            assert next(lines) == "}" and next(lines, None) is None
            return steps + [Step(effects[line], propagate=True)]
    raise AssertionError("missing final command")


@dataclass(frozen=True)
class World:
    staged: str = "absent"
    complete_name: bool = False
    compared: bool = False
    hidden: str = "absent"
    public: str = "original"
    file_synced: bool = False
    prepared: bool = False
    durable: bool = False


def committed(effect: str, world: World) -> World | None:
    """The normal effect of each named command on its exact operands."""
    match effect:
        case "allocate" if world.staged == "absent":
            return replace(world, staged="empty", complete_name=True)
        case "validate-stage" if world.complete_name:
            return world
        case "copy" if world.staged != "absent":
            return replace(world, staged="shim", file_synced=False)
        case "compare" if world.staged == "shim":
            return replace(world, compared=True)
        case "sync-file" if world.staged != "absent":
            return replace(world, file_synced=world.staged == "shim")
        case "reserve" if world.hidden == "absent" and world.staged != "absent":
            return replace(world, hidden=world.staged)
        case "release-private":
            return replace(world, staged="absent")
        case "sync-directory":
            if world.public == "original":
                return replace(world, prepared=world.hidden == "shim")
            return replace(world, durable=world.public == "shim" and world.hidden == "original")
        case "exchange" if world.hidden != "absent":
            return replace(world, public=world.hidden, hidden=world.public)
        case "remove-staged":
            return replace(world, staged="absent")
        case "remove-hidden":
            assert world.public == "original" and world.hidden == "shim", (effect, world)
            return replace(world, hidden="absent", prepared=False)
    return None


def outcomes(effect: str, world: World) -> Iterator[tuple[World, bool]]:
    # A nonzero or lost reply permits the same completed effect as a zero
    # reply. Failure can also precede the effect, or interrupt the copy.
    yield world, False
    if effect in ("remove-staged", "remove-hidden"):
        # rm -f also acknowledges errors it classifies as missing. The shell
        # discards this status, so continuing must never require disappearance.
        yield world, True
    if effect == "allocate":
        # A pipe read may end early even when mktemp itself returns zero.
        yield replace(world, staged="empty", complete_name=False), True
    if effect == "copy":
        yield replace(world, staged="wrong-bytes-0755"), True
        for temporary in ("absent", "empty", "partial", "complete-unconfirmed-mode"):
            yield replace(world, staged=temporary, file_synced=False), False
    if (after := committed(effect, world)) is not None:
        yield after, False
        yield after, True


def safe(world: World) -> None:
    # The original stays callable through the public name or its new neighbor.
    assert world.public == "original" or (
        world.public == "shim" and world.hidden == "original" and world.file_synced and world.prepared
    ), world


def authorized(effect: str, world: World) -> bool:
    match effect:
        case "copy":
            return world.complete_name
        case "sync-file":
            return world.staged == "shim" and world.compared
        case "reserve":
            return world.staged == "shim" and world.file_synced
        case "release-private":
            return world.staged == world.hidden == "shim" and world.public == "original"
        case "exchange":
            return world.staged == "absent" and world.public == "original" and world.hidden == "shim" and world.prepared
        case "sync-directory":
            if world.staged != "absent":
                return False
            return world.hidden == "shim" if world.public == "original" else world.hidden == "original"
    return True


def competing_claim(world: World) -> Iterator[World]:
    yield world
    if world.hidden == "absent":
        yield replace(world, hidden="other")


def check(steps: list[Step]) -> None:
    # A negative preflight observation allows allocation even when the
    # existing hidden entry was inaccessible to both stat and lstat.
    states = {World(), World(hidden="other")}
    healthy = World()
    staged_name_known = exchanged = False
    for i, step in enumerate(steps):
        # A lost mktemp reply can leave a file without a known pathname.
        if step.effect in ("copy", "compare", "sync-file", "reserve") or step.cleanup == "remove-staged":
            assert staged_name_known, step
        if step.effect == "allocate":
            assert not staged_name_known, step
        if step.effect == "exchange":
            assert not exchanged, step
        if step.cleanup == "remove-hidden":
            assert not exchanged, step
        assert step.propagate == (step.effect == "allocate" or i == len(steps) - 1), step
        healthy = committed(step.effect, healthy)
        assert healthy is not None, ("healthy run cannot complete", step)
        next_states = set()
        for reached in states:
            for before in competing_claim(reached):
                assert authorized(step.effect, before), (step.effect, before)
                for after, acknowledged in outcomes(step.effect, before):
                    # The installer may die at any prefix, including while a
                    # command commits. Checking the states also covers no return.
                    safe(after)
                    if before.hidden == "other":
                        assert after.hidden == "other", ("competing binding changed", step, before, after)
                    if step.effect == "reserve":
                        assert after.staged == before.staged, ("link consumed private name", step)
                    if acknowledged:
                        next_states.add(after)
                    elif step.cleanup:
                        for cleanup_start in competing_claim(after):
                            for cleaned, _ in outcomes(step.cleanup, cleanup_start):
                                safe(cleaned)
                                if cleanup_start.hidden == "other":
                                    assert cleaned.hidden == "other"
        cleanup = None
        if step.effect in ("copy", "compare", "sync-file", "reserve"):
            cleanup = "remove-staged"
        if step.effect in ("release-private", "sync-directory") and not exchanged:
            cleanup = "remove-hidden"
        assert step.cleanup == cleanup, ("failure cleanup", step)
        states = next_states
        staged_name_known |= step.effect == "validate-stage"
        exchanged |= step.effect == "exchange"
    assert states and healthy in states
    for returned_successfully in states:
        assert returned_successfully.public == "shim" and returned_successfully.durable, returned_successfully


if __name__ == "__main__":
    check(flow(Path(sys.argv[1]).read_bytes().decode("utf-8", errors="surrogateescape")))
