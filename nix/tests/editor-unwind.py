"""Check the editor boundary in pinned rustc MIR after drop elaboration."""

import re
import sys
from hashlib import sha256
from pathlib import Path

EDGE = r"\bunwind(?:: (bb\d+)| (continue|terminate\(cleanup\)|unreachable))"
RETURN = r"\breturn: (bb\d+)"
SWITCH = r"switchInt\((?:copy|move) (_\d+)\) -> \[(.*)\];"
DROP = r"drop\((.*)\) -> \["
LOCAL = r"(_\d+) = (.*);"
PLACE = r"(?:copy|move) (_\d+)"


def unique(matches, description):
    matches = tuple(matches)
    assert len(matches) == 1, (description, "expected one match", len(matches))
    return matches[0]


def successors(exit, flags):
    if switch := re.fullmatch(SWITCH, exit):
        name, choices = switch.groups()
        choices = dict(choice.split(": ") for choice in choices.split(", "))
        if name in flags:
            return (choices.get(str(flags[name]), choices["otherwise"]),)
        return choices.values()
    if jump := re.fullmatch(r"goto -> (bb\d+);", exit):
        return (jump[1],)
    if returns := re.search(RETURN, exit):
        return (returns[1],)
    assert exit in ("return;", "unreachable;"), exit
    return ()


class Body:
    def __init__(self, mir, signature):
        name, body = unique(
            ((name, body) for name, body in mir if re.search(signature, name)),
            signature,
        )
        self.name = name
        self.body = body
        self.blocks = {
            block: (bool(cleanup), [line.strip() for line in statements.splitlines()])
            for block, cleanup, statements in re.findall(
                r"^    (bb\d+)( \(cleanup\))?: \{\n(.*?)^    }",
                body,
                re.M | re.S,
            )
        }
    @staticmethod
    def after(statements, before):
        # Track the variants needed to tell an initialized drop flag from a
        # flag on a different path. All other branch outcomes remain possible.
        flags = before.copy()
        for statement in statements:
            if not (assign := re.fullmatch(LOCAL, statement)):
                # The rewrite may store its new length through an argument
                # supplied by the caller. No tracked local can alias it.
                assert re.fullmatch(r"\(\*_\d+\) = (?:copy|move) _\d+;", statement), statement
                continue
            name, value = assign.groups()
            # Once an address escapes, assignment through it need not be
            # visible in this body. Forget the old facts about that local.
            if alias := re.match(r"&(?:mut|raw (?:mut|const)) \(?(?:\*)?(_\d+)", value):
                flags.pop(alias[1], None)
            prior = None
            if value in ("const false", "const true"):
                prior = int(value == "const true")
            elif result := re.match(r"Result::<.*>::(Ok|Err)\(", value):
                prior = int(result[1] == "Err")
            elif source := re.fullmatch(PLACE + r"|discriminant\((_\d+)\)", value):
                prior = flags.get(source[1] or source[2])
            elif branch := re.match(r"<Result<.* as Try>::branch\(" + PLACE + r"\)", value):
                # Result::Ok / Err maps to ControlFlow::Continue / Break.
                prior = flags.get(branch[1])
            if prior is None:
                flags.pop(name, None)
            else:
                flags[name] = prior
        return flags

    def call(self, match):
        return unique(
            (
                block
                for block, (cleanup, lines) in self.blocks.items()
                if not cleanup and re.search(match, lines[-1])
            ),
            (self.name, match),
        )

    def at(self, target, before=(), forbidden=()):
        pending = [("bb0", {}, frozenset())]
        visited = set()
        while pending:
            block, flags, observed = pending.pop()
            key = block, tuple(sorted(flags.items())), observed
            if key in visited:
                continue
            visited.add(key)
            cleanup, (*statements, exit) = self.blocks[block]
            assert not cleanup, (self.name, block)
            flags = self.after(statements, flags)
            if block == target:
                assert set(before) <= observed, (self.name, observed)
                assert not observed.intersection(forbidden), (self.name, observed)
                yield flags
            # Record effects along the path to the editor. Effects elsewhere
            # belong to the returning law.
            observed |= {effect for effect in (*before, *forbidden) if effect in exit}
            if re.fullmatch(LOCAL, exit):
                flags = self.after((exit,), flags)
            pending.extend(
                (following, flags, observed) for following in successors(exit, flags)
            )

    def check_cleanup(self, block, flags, expected, seen=frozenset()):
        assert block not in seen, (self.name, "cleanup cycle", block)
        cleanup, (*statements, exit) = self.blocks[block]
        assert cleanup, (self.name, "continued normal execution", block)
        # Generated cleanup can sample a discriminant or change a drop flag.
        # An arbitrary operation in a cleanup statement needs its own law.
        for statement in statements:
            assert re.fullmatch(
                r"_\d+ = (?:discriminant\(.*\)|const (?:false|true));", statement
            ), (self.name, statement)
        flags = self.after(statements, flags)
        if exit == "resume;":
            assert not expected, (self.name, "missing drop", expected)
            return
        if drop := re.match(DROP, exit):
            assert expected and drop[1] == expected[0], (self.name, exit, expected)
            assert re.search(EDGE, exit)[2] == "terminate(cleanup)", (self.name, exit)
            expected = expected[1:]
        else:
            assert exit.startswith(("switchInt(", "goto -> ")), (self.name, exit)
        for following in successors(exit, flags):
            self.check_cleanup(following, flags, expected, seen | {block})


def boundary(mir, abort, signature, call, drops=(), *, file=False):
    body = Body(mir, signature)
    target = body.call(call)
    _, (*statements, exit) = body.blocks[target]
    if file:
        # The callback receives a borrow of the same owned slot that is dropped.
        borrows = [re.fullmatch(r"(_\d+) = &(_\d+);", line) for line in statements]
        owner = unique(
            (
                borrow[2]
                for borrow in borrows
                if borrow and re.search(r"\(copy _\d+, copy " + borrow[1] + r",", exit)
            ),
            (body.name, "callback file"),
        )
        assert f"debug file => {owner};" in body.body, (body.name, owner)
        drops = (owner,)
    elif drops == ("reserved",):
        owner = unique(
            (
                name
                for name in re.findall(r"debug reserved => (_\d+);", body.body)
                if any(f" = &({name}." in line for line in statements)
            ),
            (body.name, "publication reservation"),
        )
        drops = (owner,)

    edge = re.search(EDGE, exit)
    assert edge, (body.name, exit)
    before = (">::snapshot(",) if signature.startswith(r"^file\(") else ()
    forbidden = (">::resize(", ">::write(") if before else ()
    states = list(body.at(target, before, forbidden))
    assert states, (body.name, "unreachable editor")
    if abort:
        assert edge[2] == "unreachable", (body.name, edge[0])
    else:
        for flags in states:
            if edge[1]:
                body.check_cleanup(edge[1], flags, drops)
            else:
                assert edge[2] == "continue" and not drops, (body.name, edge[0], drops)


def check(path, abort):
    mir = re.findall(r"^fn ([^\n]+) \{\n(.*?)^}", path.read_text(), re.M | re.S)
    for signature, call, drops in (
        (r"^direct::edit\(", r"\bOutput<P, H, C, E>>::update\(", ("file",)),
        (r"^publish\(_1: &mut I", r"\bPublication<P, H, C, E>>::edit\(", ("file",)),
        (r"::edit\(_1: GeneratedFile,", r"\bdirect::edit::<PathBuf, std::fs::File,", ("(_1.0: std::path::PathBuf)",)),
        (r"::rewrite_text\(_1: GeneratedFile,", r"\bGeneratedFile::edit::<", ()),
        (r"::rewrite_text::\{closure#0\}\(", r"\bArtifact::<'_>::rewrite::<", ()),
        (r"::rewrite\(_1: &mut Artifact", r"= file::<&std::fs::File,", ()),
        (r"^file\(_1: &mut F,", r"\bEditor>::edit\(", ("_10",)),
        (r"::edit\(_1: F, _2: &\[u8\]", r"\bFnOnce<.*>>::call_once\(", ()),
        (r"::update\(_1: &mut DirectOutput,", r"\bArtifact::<'_>::edit_checked::<", ()),
        (r"::edit\(_1: &mut Filesystem, _2: &std::fs::File", r"\bArtifact::<'_>::edit_checked::<", ()),
        (r"::edit_checked\(_1: &std::fs::File", r"= edit_checked::<std::fs::File,", ()),
        (r"^edit_checked\(_1: &mut I,", r"\bEditing<H, E, C, R>>::invoke\(", ()),
        (r"::invoke\(_1: &mut FileInspection,", r"\bFnOnce<.*>>::call_once\(", ()),
        (r"::edit_checked::\{closure#0\}\(", r"\bFnOnce<.*>>::call_once\(", ()),
        (r"::publish\(_1: PendingOutput,", r"= publish::<PathBuf, std::fs::File,", ("_1",)),
        (r"^reservation::produce\(", r"= publish::<<A as Reservation>::Path, H,", ("reserved",)),
        (r"^output::produce\(", r"\breservation::produce::<Filesystem, Filesystem,", ()),
        (r"::publish_output\(_1: &Tool,", r"\boutput::produce::<", ()),
        (r"^direct::produce\(", r"\bdirect::edit::<P, H, C,", ()),
        (r"^edit_after\(", r"\bdirect::produce::<'_, PathBuf, std::fs::File,", ("_3",)),
        (r"::edit_output\(_1: &Tool,", r"\bedit_after::<", ()),
    ):
        boundary(mir, abort, signature, call, drops, file=drops == ("file",))
    print(f"{path.name}: editor boundaries satisfy the cleanup law")


def check_descriptor_drop(rust_source):
    # Linux File owns a Unix FileDesc, which owns an OwnedFd. The pinned
    # destructor checks descriptor liveness when enabled, then closes once.
    # A pin change must reestablish this footprint before accepting the MIR.
    sources = {
        "fs.rs": "9d6d8134748d4fa301339478ed6fdeb5fa6f555d4c39a83d66aefbdf744f4054",
        "sys/fs/mod.rs": "beea876a1583b502268458d5ed9f967d6380f38845c4b316f38cbd07c53bfe0d",
        "sys/fs/unix.rs": "61f4ef3a4b679a38182e76634f96e551ef0b21b06c5695f36187f557d1efc232",
        "sys/fd/mod.rs": "6a272e616abee71040f8bf0bd6c036f7071d05d6abae169a2125709a2c4edffe",
        "sys/fd/unix.rs": "7ae90a0b33ebe207a7025ea0637ea4b9be1ac15631079bb2ef1079a9c3d0142d",
        "os/fd/owned.rs": "baea17171eb861778e6b00c6998a16682449c9122f403401a39e1a6d1f6cfedc",
    }
    for name, digest in sources.items():
        path = rust_source / "std" / "src" / name
        assert sha256(path.read_bytes()).hexdigest() == digest, (
            f"{path}: review Linux File drop after the Rust pin changed"
        )


if __name__ == "__main__":
    unwind, abort, *rust_sources = map(Path, sys.argv[1:])
    assert rust_sources, "missing pinned Rust sources"
    for rust_source in set(rust_sources):
        check_descriptor_drop(rust_source)
    check(unwind, False)
    check(abort, True)
