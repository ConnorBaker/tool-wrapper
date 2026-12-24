"""Check resource lifetimes in pinned rustc MIR after drop elaboration."""

import re
import sys
from pathlib import Path

EDGE = r"\bunwind(?:: (bb\d+)| (continue|terminate\(cleanup\)|unreachable))"
RETURN = r"\breturn: (bb\d+)"
SWITCH = r"switchInt\((?:copy|move) (.+)\) -> \[(.*)\];"
DROP = r"drop\((.*)\) -> \["
LOCAL = r"(_\d+) = (.*);"
PLACE = r"(?:copy|move) (_\d+)"
def unique(matches, description):
    matches = tuple(matches)
    assert len(matches) == 1, (description, "expected one match", len(matches))
    return matches[0]


def forwarded(lines, operand, source):
    # rustc can move an argument into an intermediate to set a drop flag.
    return operand == source or f"{operand} = move {source};" in lines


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
    if exit.startswith("assert(") and (success := re.search(r"success: (bb\d+)", exit)):
        return (success[1],)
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
                # The response walker updates the two fields of Changes.
                if re.fullmatch(r"\(_\d+\.[01]: bool\) = (?:BitOr\(copy \(_\d+\.[01]: bool\), (?:copy|move) _\d+\)|const true);", statement):
                    continue
                # Writing through a reference does not set a local drop flag.
                assert re.fullmatch(
                    r"(?:\(\*_\d+\)|\(\(\*_1\)\.1: u64\)) = (?:copy|move) _\d+;",
                    statement,
                ), statement
                continue
            name, value = assign.groups()
            # Once an address escapes, assignment through it need not be
            # visible in this body. Forget the old facts about that local.
            if alias := re.match(r"&(?:mut|raw (?:mut|const)) \(?(?:\*)?(_\d+)", value):
                flags.pop(alias[1], None)
            # A Files projection identifies Kind's second variant. During
            # cleanup rustc samples the discriminant again to guard Word's drop.
            if files := re.fullmatch(r"copy \(\((_[0-9]+) as Files\)\.0: &\[u8\]\)", value):
                flags[files[1]] = 1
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

    def site(self, anchor, operands):
        block = self.call(anchor)
        _, (*statements, exit) = self.blocks[block]
        match = re.search(operands, exit)
        assert match, (self.name, exit, operands)
        return block, statements, match

    def returning(self, *patterns, abort=None):
        block = "bb0"
        for pattern in patterns:
            cleanup, lines = self.blocks[block]
            assert not cleanup and re.fullmatch(pattern + r" -> \[.*\];", " ".join(lines)), (self.name, lines)
            if abort is not None:
                self.check_unwind_edge(lines[-1], {}, abort, ())
            block = re.search(RETURN, lines[-1])[1]
        assert self.blocks[block] == (False, ["return;"]), self.name

    def at(self, target, before=(), forbidden=(), *, entry=None):
        for flags, observed in self.paths(target, (*before, *forbidden), entry=entry):
            assert set(before) <= observed, (self.name, observed)
            assert not observed.intersection(forbidden), (self.name, observed)
            yield flags

    def paths(self, target, effects, *, entry=None):
        start, initial = ("bb0", {}) if entry is None else entry
        pending = [(start, initial, frozenset())]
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
                yield flags, observed
            observed |= {effect for effect in effects if effect in exit}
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

    def check_unwind_edge(self, exit, flags, abort, drops):
        edge = re.search(EDGE, exit)
        assert edge, (self.name, exit)
        if abort:
            assert edge[2] == "unreachable", (self.name, edge[0])
        elif edge[1]:
            self.check_cleanup(edge[1], flags, drops)
        else:
            assert edge[2] == "continue" and not drops, (self.name, edge[0], drops)

    def check_unwind(self, target, abort, drops, *, before=(), forbidden=()):
        exit = self.blocks[target][1][-1]
        states = list(self.at(target, before, forbidden))
        assert states, (self.name, "unreachable call", target)
        for flags in states:
            self.check_unwind_edge(exit, flags, abort, drops)

    def retirement(self, block, owner):
        cleanup, (*statements, call) = self.blocks[block]
        assert not cleanup, (self.name, block)
        temp, field = unique(
            (match.groups() for line in statements
             if (match := re.fullmatch(rf"(_\d+) = move \(({owner})\.2: .*\);", line))),
            (self.name, "move of retained staging directory"),
        )
        actual = re.fullmatch(rf"(_\d+) = close_stage\(move {temp}\) -> .*", call)
        assert actual, (self.name, field, call)
        resume = re.search(RETURN, call)[1]
        return resume, actual[1]

    def staging_report(self, block, reply):
        cleanup, (*statements, call) = self.blocks[block]
        actual = re.fullmatch(rf"_\d+ = remove_attempt::<.*>\({PLACE}, {PLACE}\) -> .*", call)
        assert not cleanup and actual and forwarded(statements, actual[2], reply), (self.name, block, call)


def reservation_drops(owner):
    return f"({owner}.0: output::publication::Staged)", f"({owner}.2: tempfile::TempDir)"


def returning_exec(mir, abort):
    # The public caller must hand the same command and the entire returned
    # error to the verified driver. A fresh errno loses non-OS failures.
    caller = Body(mir, r"::exec\(_1: &Tool, _2: Command\)")
    attempt, init, call = caller.site(r"= unix_exec\(", rf"^(_\d+) = unix_exec\({PLACE}\)")
    error, command = call.groups()
    assert attempt == "bb0" and f"{command} = &mut _2;" in init
    name, _, label = caller.site(r"= Tool::name\(", r"^(_\d+) = Tool::name\(copy _1\)")
    handoff, moves, args = caller.site(
        r"= after_failure\(", rf"^_0 = after_failure\(copy {label[1]}, {PLACE}, {PLACE}\)"
    )
    assert re.search(RETURN, call.string)[1] == name and re.search(RETURN, label.string)[1] == handoff
    assert forwarded(moves, args[1], "_2") and forwarded(moves, args[2], error)
    returned = caller.blocks[re.search(RETURN, args.string)[1]][1]
    assert returned[-1] == "return;" and all(re.fullmatch(r"_\d+ = const false;", s) for s in returned[:-1])
    caller.check_unwind(attempt, abort, ("_2",))
    caller.check_unwind(name, abort, (error, "_2"))
    caller.check_unwind(handoff, abort, ())
    Body(mir, r"^launch_failed\(").returning(
        r"(_\d+) = Line::<&OsStr, &std::io::Error>::Exec\(copy _1, copy _2, copy _3\); _\d+ = diagnostic::stderr\(move \1\)",
        abort=abort,
    )


def supervised_parent(mir, abort):
    # Bind the Linux child methods to the same handle, request, recipient
    # and delivered signal that the supervision proof uses.
    child = r"^process::linux::<impl at .*>::{}\(_1: &mut Supervised<"
    handle = r"&\(\(\*_1\)\.0: std::process::Child\);"
    Body(mir, child.format("wait")).returning(
        rf"(_\d+) = {handle} _0 = waiting::wait\(copy \1, copy _2\)", abort=abort)
    Body(mir, child.format("forward")).returning(
        rf"(_\d+) = {handle} _5 = child_pid\(copy \1\)",
        r"(_\d+) = copy \(_3\.0: i32\); _\d+ = forwarding::send\(move _5, copy _2, move \1\)",
        abort=abort,
    )

    # The namespace-relative check follows successful registration.
    parent = Body(mir, r"^registered_parent\(\)")
    arm, _, call = parent.site(r"set_parent_process_death_signal\(", r"(_\d+) = set_parent_process_death_signal\(")
    assert arm == "bb0"
    cut = re.search(RETURN, call.string)[1]
    query = parent.call(r"rustix::process::getppid\(\)")
    assert list(parent.at(query, entry=(cut, {call[1]: 0})))
    assert not list(parent.at(query, entry=(cut, {call[1]: 1})))
    assert list(parent.at(parent.call(r"^return;$"), before=("getppid()",), entry=(cut, {call[1]: 0})))

    Body(mir, r"^child_hook::install\(_1: &mut Command, _2: ChildSetup, _3: Option<File>\)").returning(
        r"(_\d+) = (\{closure@[^}]+\}) \{ owner: move _3, setup: copy _2 \}; _\d+ = register_hook::<\2>\(copy _1, (?:copy|move) \1\)",
        abort=abort,
    )
    hook = Body(mir, r"^child_hook::install::\{closure#0\}")
    initial, _, sample = hook.site(r"registered_parent\(", r"^(_\d+) = registered_parent\(\)")
    decision, operands, call = hook.site(r"launch::before_exec\(", rf"launch::before_exec\(copy {sample[1]}, {PLACE}\)")
    _, _, setting = hook.site(r"fcntl_setfd::", r"(_\d+) = fcntl_setfd::<&File>\(")
    # No duplicate skips fcntl. Only success joins that edge to registration.
    assert hook.blocks["bb0"][1][0].endswith("= &((*_1).0: std::option::Option<std::fs::File>);")
    assert f"0: {initial}," in hook.blocks["bb0"][1][-1]
    check = re.search(RETURN, setting.string)[1]
    assert next(hook.at(initial, entry=(check, {setting[1]: 0})), None) is not None
    assert not list(hook.at(initial, entry=(check, {setting[1]: 1})))
    assert re.search(RETURN, sample.string)[1] == decision
    assert operands == [f"{call[1]} = &((*_1).1: process::launch::ChildSetup);"]
    Body(mir, r"::restore\(_1: &ChildSetup\)").returning(
        r"(_\d+) = &\(\(\*_1\)\.1: libc::sigset_t\); (_\d+) = &\(\(\*_1\)\.2: libc::sigaction\); "
        r"_0 = signals::restore\(copy \1, copy \2\)", abort=abort,
    )

    scope = Body(mir, r"^process::linux::supervise\(_1: &mut Command,")
    launch = scope.call(r"launch::run\(copy _1, copy _2,")
    scope.check_unwind(launch, abort, ())

    # Both callers transfer the original command to the same owner. An
    # escaping panic during supervision crosses the guard before the command.
    plain = Body(mir, r"^run_command\(_1: Command,")
    plain.returning(r"_3 = Option::<&OsStr>::None; _0 = run_command_report\(copy _1, copy _2, move _3\)", abort=abort)
    cli = Body(mir, r"::run_then\(_1: &Tool,")
    handoff, args, send = cli.site(r"= run_command_report\(", rf"= run_command_report\({PLACE}, {PLACE}, {PLACE}\)")
    name, moves, fetch = cli.site(r"= Tool::name\(", r"(_\d+) = Tool::name\(copy _1\)")
    assert re.search(RETURN, fetch.string)[1] == handoff and (send[1] == "_2" or f"{send[1]} = move _2;" in moves)
    assert f"{send[3]} = Option::<&OsStr>::Some(copy {fetch[1]});" in args
    cli.check_unwind(handoff, abort, ("_4", "_3"), before=("ScratchDirectory::lease)", "Tool::name("))

    owner = Body(mir, r"^run_command_report\(_1: Command,")
    supervise_call = "process::linux::supervise("
    program_call = "Command::get_program("
    native = re.escape(supervise_call)
    supervise, lines, observed = owner.site(native, rf"^(_\d+) = {native}copy (_\d+),")
    report, ref = observed.groups()
    assert f"{ref} = &mut _1;" in lines, observed.string
    owner.check_unwind(supervise, abort, ("_1",))
    transfer, lines, operands = owner.site(
        r"retire_command::<", r">\(const \(\), move (_\d+), copy _3, copy (_\d+),"
    )
    assert {f"{operands[1]} = move _1;", f"{operands[2]} = &{report};"} <= set(lines), operands.string
    writer_type, retire_type = re.findall(r"const ZeroSized: (\{closure@[^}]+\})", operands.string)
    owner.check_unwind(transfer, abort, (report,), before=(supervise_call,))
    returned = owner.call(r"^return;$")
    if report == "_0":
        assert not any(line.startswith("_0 = ") and supervise_call not in line
                       for _, lines in owner.blocks.values() for line in lines)
    else:
        assert f"_0 = move {report};" in owner.blocks[returned][1]
    assert list(owner.at(returned, before=("retire_command::<",)))

    def adapter(closure, input):
        return Body(mir, rf"^run_command_report::\{{closure#\d+\}}\(_1: {re.escape(closure)}, _2: \(\), _3: {input}")

    writer = adapter(writer_type, "&Command,")
    _, _, name = writer.site(re.escape(program_call), r"^(_\d+) = Command::get_program\(copy _3\) ->")
    writer.returning(
        rf"{name[1]} = Command::get_program\(copy _3\)",
        rf"_\d+ = launch_failed\(copy _4, copy {name[1]}, copy _5\)",
        abort=abort,
    )
    adapter(retire_type, r"Command\)").returning(r"_\d+ = std::mem::drop::<Command>\((?:copy|move) _3\)", abort=abort)

    driver = Body(mir, r"^retire_command\(_1: A, _2: C,")
    write_effect = "as FnOnce<(A, &C, N, &E)>>::call_once("
    retire_effect = "as FnOnce<(A, C)>>::call_once("

    def arguments(effect, closure, tuple_fields):
        call = re.escape(effect)
        block, lines, invocation = driver.site(call, call + PLACE + ", " + PLACE)
        receiver, operands = invocation.groups()
        assert receiver == closure or f"{receiver} = move {closure};" in lines, invocation.string
        fields = unique((line for line in lines if line.startswith(f"{operands} = (")), invocation.string)
        return block, lines, re.fullmatch(tuple_fields, fields)

    writing, lines, operands = arguments(
        write_effect, "_5", r"_\d+ = \(" + ", ".join([PLACE] * 4) + r"\);"
    )
    assert f"{operands[2]} = &_2;" in lines, lines
    assert any(" as LaunchFailed).0: E)" in line for line in lines), lines
    driver.check_unwind(writing, abort, ("_6", "_2"), forbidden=(retire_effect,))

    retiring, lines, operands = arguments(retire_effect, "_6", r"_\d+ = \(" + PLACE + r", move (_\d+)\);")
    assert f"{operands[2]} = move _2;" in lines, lines
    exit = driver.blocks[retiring][1][-1]
    if abort:
        driver.check_unwind(retiring, abort, ())
    else:
        resume = re.search(RETURN, exit)[1]
        receipt = re.fullmatch(r"_0 = \(move (_\d+), move _\d+\);", driver.blocks[resume][1][0])[1]
        paths = list(driver.paths(retiring, (write_effect,)))
        assert {bool(effects) for _, effects in paths} == {False, True}, (driver.name, paths)
        for flags, effects in paths:
            driver.check_unwind_edge(exit, flags, abort, (receipt,) if effects else (receipt, "_5"))
    assert list(driver.at(driver.call(r"^return;$"), before=(retire_effect,)))

    preparation = Body(mir, r"^launch::run\(_1: &mut Command,")
    block_signal = "signals::block("
    block_call = re.escape(block_signal)
    block, _, observed = preparation.site(block_call, rf"^(_\d+) = {block_call}copy _4\) ->")
    bridge, lines, setup = preparation.site(
        r"run_blocked\(", r"^_0 = run_blocked\(copy _1, copy _2, copy (_\d+), copy _4\) ->"
    )
    saved = unique((line for line in lines if f"({observed[1]} as Ok)" in line), observed.string)
    values = re.match(r"(_\d+) = ", saved)[1]
    fields = re.fullmatch(
        rf"{setup[1]} = ChildSetup \{{ parent: copy _3, mask: copy (_\d+), action: copy (_\d+) \}};", lines[-1]
    )
    for index, local in enumerate(fields.groups()):
        assert any(line.startswith(f"{local} = copy ({values}.{index}:") for line in lines), lines
    preparation.check_unwind(block, abort, ())
    preparation.check_unwind(bridge, abort, (), before=(block_signal,))

    driver = Body(mir, r"^run_blocked\(_1: &mut Command,")
    guard = unique(re.findall(r"debug guard => (_\d+);", driver.body), "caller restoration guard")
    first = driver.blocks["bb0"][1]
    init = unique((line for line in first if line.startswith(f"{guard} = ")), guard)
    saved = re.fullmatch(rf"{guard} = RestoreOnUnwind::<'_>\(copy (_\d+)\);", init)
    assert saved and f"{saved[1]} = &_3;" in first[:first.index(init)], init
    # The group and the hook receive the original command and saved pair.
    choose, _, selection = driver.site(r" = choose\(", r"(_\d+) = choose\(\)")
    configure = driver.call(rf" = configure\(copy _1, copy {selection[1]}\)")
    install, lines, handoff = driver.site(r"child_hook::install\(", rf"child_hook::install\(copy _1, copy _3, {PLACE}\)")
    assert any(line.startswith(f"{handoff[1]} = move ((") and " as Ok).0: std::option::Option<std::fs::File>" in line for line in lines)
    spawn = driver.call(r"process::linux::spawn\(copy _1, copy _4\)")
    for block in (choose, configure, install, spawn):
        driver.check_unwind(block, abort, (guard,))
    child = unique(re.findall(r"debug child => (_\d+);", driver.body), "supervised child owner")
    account, _, operands = driver.site(r"\baccount::<", r"\(copy (_\d+), move _\d+,")
    group = driver.call(r"process::group::Group::shared\(")
    assert f"{operands[1]} = &mut {child};" in driver.blocks[group][1], operands.string
    assert f"::shared(copy {selection[1]})" in driver.blocks[group][1][-1]
    for block in (group, account):
        driver.check_unwind(block, abort, (child, guard))

    restore, lines, ordinary = driver.site(r"ChildSetup::restore\(", rf"ChildSetup::restore\({PLACE}\)")
    assert f"{ordinary[1]} = &_3;" in lines, ordinary.string
    outcome = unique(re.findall(r"debug outcome => (_\d+);", driver.body), "primary outcome owner")
    driver.check_unwind(restore, abort, (outcome, guard))
    normal, lines, disarm = driver.site(r"forget::<RestoreOnUnwind", rf"forget::<RestoreOnUnwind<'_>>\({PLACE}\)")
    assert re.search(RETURN, ordinary.string)[1] == normal and forwarded(lines, disarm[1], guard)
    assert list(driver.at(normal, before=("ChildSetup::restore(",)))
    assert not any(not cleanup and re.match(rf"drop\({guard}\)", lines[-1])
                   for cleanup, lines in driver.blocks.values())

    guard_drop = Body(mir, r"::drop\(_1: &mut RestoreOnUnwind<'_>\)")
    restoring, lines, call = guard_drop.site(r"ChildSetup::restore\(", rf"ChildSetup::restore\({PLACE}\)")
    assert restoring == "bb0"
    assert any(line.startswith(f"{call[1]} = no_retag copy ((*_1).0: &") for line in lines)
    guard_drop.check_unwind_edge(call.string, {}, abort, ())


def boundary(mir, abort, signature, call, drops=()):
    body = Body(mir, signature)
    target = body.call(call)
    _, (*statements, exit) = body.blocks[target]
    if drops == ("reserved",):
        drops = reservation_drops("_1")
        actual = re.fullmatch(rf"_\d+ = publication::publish::<C>\({PLACE}, {PLACE}, {PLACE}\) -> .*", exit)
        assert actual and forwarded(statements, actual[3], "_2"), body.name
        assert f"{actual[1]} = &{drops[0]};" in statements
        assert f"{actual[2]} = copy (_1.1: output::publication::RenameMode);" in statements
        pair = re.match(r"(_\d+) = ", exit)[1]
        discard = re.search(RETURN, exit)[1]
        _, (*moves, drop) = body.blocks[discard]
        outcome, unused = (
            unique((move[1] for line in moves if
                    (move := re.fullmatch(rf"(_\d+) = move \({pair}\.{field}: .*\);", line))),
                   (body.name, pair, field))
            for field in (0, 1)
        )
        operand = re.fullmatch(rf"_\d+ = std::mem::drop::<Option<.*>>\({PLACE}\) -> .*", drop)
        assert operand and (operand[1] == unused or f"{operand[1]} = move {unused};" in moves), (body.name, drop)
        body.check_unwind(discard, abort, (outcome, *drops))
        resume, reply = body.retirement(re.search(RETURN, drop)[1], "_1")
        body.staging_report(resume, reply)

    body.check_unwind(target, abort, drops)


PUBLICATION = r"^publication::publish\(_1: &Staged,"


def checked_editor(body, abort, owner, entry, editor):
    block, moves, call = body.site(r"::edit_checked::<", rf"::edit_checked::<C>\({PLACE}, {PLACE}, {PLACE}\)")
    assert f"{call[1]} = &{owner};" in moves and forwarded(moves, call[3], editor)
    assert f"{call[2]} = copy (({entry}.0: file_identity::Version).1: u64);" in moves
    body.check_unwind(block, abort, (owner,))


def staged_owner(body, flags):
    _, _, opened = body.site(r"open_bytes\(", rf"^(_\d+) = open_bytes\({PLACE}, const installed_open::{flags}\)")
    _, moves, retired = body.site(r"retire_file\(", rf"retire_file\({PLACE}\)")
    name = rf"(_\d+) = move \(\({opened[1]} as Ok\).0: std::fs::File\);"
    source = unique(re.findall(name, body.body), body.name)
    owner = source if flags == "OPEN_DIRECTORY" else unique(re.findall(rf"(_\d+) = move {source};", body.body), body.name)
    assert forwarded(moves, retired[1], owner), (body.name, "wrong file retired")
    return owner, opened[2]


def publication_retirement(mir, abort):
    close = Body(mir, r"^(?:installed_open::)?retire_file\(_1: File\)")
    close.returning(r"_\d+ = (?:installed_open::)?drop_file\((?:copy|move) _1\)", abort=abort)
    drop = Body(mir, r"^(?:installed_open::)?drop_file\(_1: File\)")
    drop.returning(r"_\d+ = std::mem::drop::<File>\((?:copy|move) _1\)", abort=abort)

    publication = Body(mir, PUBLICATION)
    file, path = staged_owner(publication, "OPEN_GENERATED")
    _, moves, inspected = publication.site(r"inspect_file\(", rf"^(_\d+) = inspect_file\({PLACE}\)")
    assert f"{inspected[2]} = &{file};" in moves
    _, moves, prepare = publication.site(r"::prepare\(", rf"::prepare\(copy {path}, {PLACE}, {PLACE}, copy _2, {PLACE}, {PLACE}\)")
    assert f"{prepare[3]} = &{file};" in moves
    assert f"{prepare[4]} = copy (({inspected[1]} as Ok).0: file_identity::Entry);" in publication.body
    checked_editor(publication, abort, file, prepare[4], "_3")

    prepared = Body(mir, r"^publication::prepare\(")
    parent, directory = staged_owner(prepared, "OPEN_DIRECTORY")
    block, moves, call = prepared.site(r"::install\(", rf"::install\(copy _1, {PLACE}, copy _3, copy _4\)")
    assert directory == "_2" and f"{call[1]} = &{parent};" in moves
    prepared.check_unwind(block, abort, (parent,), before=("sync_file(copy _5)", "recheck_stage(copy _1)"))
    install = Body(mir, r"^publication::install\(")
    sync = install.call(r"sync_file\(copy _2\)")
    assert list(install.at(sync, before=("check_name(copy _2, copy _3)", "rename_file(copy _1, copy _2, copy _3,")))

    returned = publication.call(r"^return;$")
    assert list(publication.at(returned, forbidden=("drop(_3)", "std::mem::drop::<C>(")))
    stat, edit, retire = "inspect_file(", "edit_checked::<C>", "retire_file("

    # An unused editor leaves the body with the checked report. If a file was
    # acquired, its actual retire call precedes the handoff to the caller.
    inspected = set()
    for block, (cleanup, lines) in publication.blocks.items():
        if cleanup:
            continue
        for line in lines:
            if some := re.fullmatch(rf"_\d+ = Option::<C>::Some\({PLACE}\);", line):
                assert forwarded(lines, some[1], "_3"), (publication.name, line)
                for flags, before in publication.paths(block, (stat, edit, retire)):
                    for _, after in publication.paths(returned, (stat, edit, retire), entry=(block, flags)):
                        observed = before | after
                        assert edit not in observed, (publication.name, "transferred editor returned")
                        if stat in observed:
                            assert retire in observed, (publication.name, "editor returned before staged file retirement")
                        inspected.add(stat in observed)
    assert inspected == {False, True}, (publication.name, "missing unused-editor branch")


def reservation_failure(body, reserve, returned, abort):
    # Reserve takes the original path before any use of these owned arguments.
    owners = ("_3", "_2")
    assert all(f"debug {name} => {owner};" in body.body
               for name, owner in zip(("editor", "build"), owners))
    assert reserve == "bb0", (body.name, reserve)
    _, (*initial, call) = body.blocks[reserve]
    drop_flag = r"_\d+ = const (?:true|false);"
    assert all(re.fullmatch(drop_flag, line) for line in initial), (body.name, initial)
    supplied = re.fullmatch(r"(_\d+) = reservation::reserve\(copy _1\) -> .*", call)[1]
    flags = body.after(initial, {})
    body.check_unwind_edge(call, flags, abort, owners)

    _, (discriminant, select) = body.blocks[re.search(RETURN, call)[1]]
    tag = re.fullmatch(rf"(_\d+) = discriminant\({supplied}\);", discriminant)[1]
    failed = re.fullmatch(rf"switchInt\((?:copy|move) {tag}\) -> \[0: bb\d+, 1: (bb\d+), .+\];", select)[1]

    # The verified constructor turns the original reservation error into a
    # NoOwner report before the unused editor and builder retire.
    _, (payload, construct) = body.blocks[failed]
    source = re.fullmatch(rf"(_\d+) = move \(\({supplied} as Err\)\.0: .*PublicationError<.*>\);", payload)
    assert source, (body.name, "original reservation error discarded", payload)
    made = re.fullmatch(rf"(_\d+) = unreserved::<.*>\((?:copy|move) {source[1]}\) -> .*", construct)
    assert made, (body.name, "reservation error replaced", construct)
    body.check_unwind_edge(construct, flags, abort, owners)
    join = re.search(RETURN, construct)[1]
    seen = set()
    while len(body.blocks[join][1]) == 1:
        assert join not in seen, (body.name, "cycle before the reservation report", join)
        seen.add(join)
        cleaning, (jump,) = body.blocks[join]
        assert not cleaning, (body.name, join)
        join = re.fullmatch(r"goto -> (bb\d+);", jump)[1]
    _, (report, exit) = body.blocks[join]
    assert re.fullmatch(rf"_0 = (?:move|copy) {made[1]};", report), (body.name, "reservation report changed", report)
    assert exit.startswith(("switchInt(", "goto -> ")), (body.name, exit)

    def walk(block, flags, remaining, seen=frozenset()):
        assert block not in seen, (body.name, "reservation failure cycle", block)
        cleaning, (*statements, exit) = body.blocks[block]
        assert not cleaning and all(re.fullmatch(drop_flag, line) for line in statements), (body.name, block)
        flags = body.after(statements, flags)
        if exit == "return;":
            assert block == returned and not remaining, (body.name, "missing reservation failure drops", remaining)
            return
        if drop := re.match(DROP, exit):
            assert remaining and drop[1] == remaining[0], (body.name, "reservation failure drop order", remaining, exit)
            remaining = remaining[1:]
            body.check_unwind_edge(exit, flags, abort, remaining)
        else:
            assert exit.startswith(("switchInt(", "goto -> ")), (body.name, "unexpected reservation failure effect", exit)
        for following in successors(exit, flags):
            walk(following, flags, remaining, seen | {block})

    for following in successors(exit, flags):
        walk(following, flags, owners)


def output_admission(body, report):
    """Only the accepting branch retires the borrowed report before editing."""
    check, init, result = body.site(r"::authorizes_edit\(", rf"^(_\d+) = .*::authorizes_edit\({PLACE}\) ->")
    assert init[-1] == f"{result[2]} = &{report};"
    _, (branch,) = body.blocks[re.search(RETURN, result.string)[1]]
    refused, allowed = (next(iter(successors(branch, {result[1]: bit}))) for bit in (0, 1))
    retire, moves, drop = body.site(
        r"std::mem::drop::<launch::Report<", rf"std::mem::drop::<launch::Report<.*>>\({PLACE}\) ->",
    )
    assert allowed == retire and forwarded(moves, drop[1], report)
    return check, re.search(RETURN, drop.string)[1], refused


def once(body, signature, arity):
    """Recover the actual receiver and tuple fields for an FnOnce call."""
    block, moves, call = body.site(
        signature, rf"^(_\d+) = .*>>::call_once\({PLACE}, {PLACE}\) ->",
    )
    pattern = rf"{call[3]} = \(" + ", ".join([PLACE] * arity) + ("," if arity == 1 else "") + r"\);"
    args = unique((m.groups() for line in moves if (m := re.fullmatch(pattern, line))), call.string)
    return block, moves, call, args


def completion_owners(mir, abort):
    # Both continuations consume the original callback after scratch release.
    body = Body(mir, r"^producer::finish\(")
    release, _, call, args = once(body, r"as FnOnce<\(S,\)>", 1)
    assert release == "bb0" and call[2] == "_4" and args == ("_2",)
    body.check_unwind(release, abort, ("_6", "_5", "_3", "_1"))
    ready = call[1]
    for result, receiver, other in (("B", "_5", "_6"), (r"\(B, Result<\(\), E>\)", "_6", "_5")):
        block, moves, invoke, args = once(body, rf"-> {result} as FnOnce<\(A, C\)>", 2)
        for dest, owner in zip((invoke[2], *args), (receiver, ready, "_3")):
            assert dest == owner or f"{dest} = move {owner};" in moves, invoke.string
        body.check_unwind(block, abort, (other, "_1"), before=("as FnOnce<(S,)>", "::authorizes_edit("))

    cli = Body(mir, r"::run_then\(_1: &Tool,")
    run, _, handoff = cli.site(r"= run_command_report\(", r"^(_\d+) = run_command_report\(")
    finish, moves, send = cli.site(
        r"producer::finish::<",
        rf">\({PLACE}, {PLACE}, {PLACE}, std::mem::drop::<Option<ScratchDirectory>>, ",
    )
    assert re.search(RETURN, handoff.string)[1] == finish
    for dest, owner in zip(send.groups(), (handoff[1], "_3", "_4")):
        assert dest == owner or f"{dest} = move {owner};" in moves, send.string
    cli.check_unwind(finish, abort, ())
    discard, invoke = re.findall(r"const ZeroSized: (\{closure@[^}]+\})", send.string)
    for closure, operation in ((discard, "std::mem::drop"), (invoke, "call_completion")):
        effect = Body(mir, rf"::run_then::\{{closure#\d+\}}\(_1: {re.escape(closure)}, _2: \(\),")
        assert effect.call(rf"= {operation}::<.*>\((?:copy|move) _3\)") == "bb0"


def reservation_forwarding(mir):
    pending = Body(mir, r"::publish\(_1: PendingOutput,")
    pending.returning(r"_3 = move \(_1.0: output::reservation::Reserved\); _0 = Reserved::publish::<.*>\(move _3, copy _2\)")
    output = Body(mir, r"^output::publish\(")
    _, _, spelling = output.site(r"Path::as_os_str\(", r"^(_\d+) = .*Path::as_os_str\(copy _1\)")
    block, _, data = output.site(r"OsStrExt>::as_bytes\(", rf"^(_\d+) = .*::as_bytes\(copy {spelling[1]}\)")
    assert re.search(RETURN, spelling.string)[1] == block
    handoff, statements, captures = output.site(r"produce::<", rf"^_0 = produce::<.*>\(copy {data[1]}, {PLACE}, {PLACE}\) ->")
    assert re.search(RETURN, data.string)[1] == handoff
    assert all(forwarded(statements, arg, src) for arg, src in zip(captures.groups(), ("_2", "_3")))
    assert output.blocks[re.search(RETURN, captures.string)[1]] == (False, ["return;"]), output.name


RUN = "run_command("


def spawn_boundary(mir, abort):
    # Inspect the installed guard and the retirement of a placeholder.
    Body(mir, r"^process::linux::spawn\(_1: &mut Command,").site(r"stdio::spawn\(", r"stdio::spawn\(copy _1\)")
    Body(mir, r"^stdio::spawn\(_1: &mut Command\)").returning(
        r"_0 = protect\(copy _1, const 0_u32\)", abort=abort)
    guard = Body(mir, r"^protect\(_1: &mut Command, _2: u32\)")
    _, _, spawn = guard.site(r"Command::spawn\(", r"(_\d+) = Command::spawn\(copy _1\)")
    guard.check_unwind_edge(spawn.string, {}, abort, ())
    cleanup, (value, jump) = guard.blocks[re.search(RETURN, spawn.string)[1]]
    assert not cleanup and value == f"_0 = move {spawn[1]};", value
    assert guard.blocks[re.fullmatch(r"goto -> (bb\d+);", jump)[1]] == (False, ["return;"]), jump
    Body(mir, r"^retire_placeholder\(_1: OwnedFd\)").returning(
        r"_\d+ = std::mem::drop::<OwnedFd>\(copy _1\)", abort=abort)


def terminal_retirement(mir, abort):
    # The Linux probes and the Verus observer share the driver. Check the
    # actual calls and their projections on both sides of the File drop.
    Body(mir, r"^process::group::process_group\(\)").returning(r"_0 = libc::getpgrp\(\)", abort=True)
    Body(mir, r"^foreground_group\(_1: &File\)").returning(
        r"_3 = rustix::termios::tcgetpgrp::<&File>\(copy _1\)",
        r"_2 = Result::<rustix::process::Pid, Errno>::ok\(move _3\)",
        r"_0 = Option::<rustix::process::Pid>::map::<i32, .*>\(move _2, rustix::process::Pid::as_raw_pid\)",
        abort=abort,
    )
    stream = Body(mir, r"^terminal_stream\(_1: i32\)")
    assert stream.blocks["bb0"] == (False, ["_2 = libc::tcgetpgrp(copy _1) -> [return: bb1, unwind unreachable];"])
    assert stream.blocks["bb1"] == (False, ["_0 = Gt(move _2, const 0_i32);", "return;"])

    choice = Body(mir, r"^choose\(\) -> process::group::Group$")
    owner = unique(re.findall(r"(_\d+) = move \(\(_\d+ as Some\)\.0: std::fs::File\);",
                              choice.body), "terminal owner")
    assert f"debug tty => {owner};" in choice.body
    group, _, query = choice.site(r"::process_group\(", r"(_\d+) = process::group::process_group\(\)")
    observe, borrows, sample = choice.site(r"foreground_group\(", r"foreground_group\(" + PLACE)
    release = "std::mem::drop::<File>"
    retire, moves, drop = choice.site(release, release + r"\(" + PLACE)
    assert f"{sample[1]} = &{owner};" in borrows
    assert forwarded(moves, drop[1], owner)
    choice.check_unwind(group, abort, (owner,))
    choice.check_unwind(observe, abort, (owner,), before=("::process_group(",), forbidden=(release,))
    choice.check_unwind(retire, abort, (), before=("::process_group(",))

    _, (compare, branch) = choice.blocks[re.search(RETURN, query.string)[1]]
    visible = re.fullmatch(rf"(_\d+) = Gt\(copy {query[1]}, const 0_i32\);", compare)[1]
    skip = re.fullmatch(rf"switchInt\(copy {visible}\) -> \[0: (bb\d+), otherwise: {observe}\];", branch)[1]
    assert list(choice.at(retire, forbidden=("foreground_group(",), entry=(skip, {})))
    assert list(choice.at(retire, entry=(observe, {})))
    _, (decision,) = choice.blocks[re.search(RETURN, drop.string)[1]]
    led = re.fullmatch(rf"switchInt\(copy {visible}\) -> \[0: (bb\d+), otherwise: bb\d+\];", decision)[1]
    assert choice.blocks[led][1][0].endswith(" = process::group::Group::ChildLed;")
    choice.check_unwind(choice.call(r"probe_standard\("), abort, (), before=(release,),
                        forbidden=(f"drop({owner})",))


def io_payloads(mir, abort):
    # Verus has the native ErrorKind and payload laws. Check the instantiation
    # of the standard constructor, including the value moved into its box.
    constructor = r"_0 = alloc::io::error::<impl std::io::Error>::new::"
    for name, payload in (("read", "ReadError"), ("response", "Cause")):
        Body(mir, rf"^wrap_{name}\(").returning(
            constructor + rf"<{payload}>\(copy _1, copy _2\)", abort=abort,
        )
    Body(mir, r"^invalid_data\(").returning(
        r"(_\d+) = InvalidData; " + constructor + r"<&str>\(move \1, copy _1\)", abort=abort,
    )


def input_storage(mir, abort):
    # Public entry points pass the original owners, name, bytes and grammar
    # to the shared drivers. Only the thin dependency calls have trusted bodies.
    files = r"^files::<impl .*>::"
    owners = r"(_\d+) = &mut \(\(\*_1\)\.0: std::vec::Vec<std::fs::File>\); "
    Body(mir, r"^anonymous_file\(").returning(r"_0 = memfd_file\(copy _1\)", abort=abort)
    Body(mir, files + r"stage\(").returning(
        owners + r"_0 = store\(copy \1, copy _2, copy _3\)", abort=abort,
    )
    Body(mir, files + r"reserve\(").returning(
        owners + r"_0 = inputs::reserve\(copy \1, copy _2\)", abort=abort,
    )
    Body(mir, r"^returning_memfd\(").returning(
        r"_0 = rustix::fs::memfd_create::<&CStr>\(copy _1, const rustix::fs::MemfdFlags::CLOEXEC\)",
        abort=abort,
    )
    Body(mir, r"^returning_duplicate\(").returning(
        r"_0 = fcntl_dupfd_cloexec::<&File>\(copy _1, copy _2\)", abort=abort,
    )
    Body(mir, r"^installed_open::write_at\(").returning(
        r"(_\d+) = &\(\*_1\); _0 = <File as FileExt>::write_all_at\(move \1, copy _2, copy _3\)",
        abort=abort,
    )


def staged_rewrite(mir, abort):
    # The wrapper passes the complete read and the original editor to the
    # verified decision. Until the handoff it owns cleanup of that editor.
    entry = Body(mir, r"::stage_rewrite\(_1:")
    read, init, args = entry.site(r"read_regular\(", rf"(_\d+) = read_regular\(copy _3, {PLACE}\)")
    budget = re.fullmatch(rf"{args[2]} = &mut (_\d+);", init[-1])
    assert read == "bb0" and budget and init[-2] == f"{budget[1]} = const core::num::<impl usize>::MAX;"
    entry.check_unwind(read, abort, ("_4",))
    call, moves, handoff = entry.site(
        "stage_replacement::",
        rf"_0 = stage_replacement::<.*>\(copy _1, copy _2, (?:copy|move) {args[1]}, {PLACE}\)",
    )
    assert handoff[1] == "_4" or moves[-1] == f"{handoff[1]} = move _4;"
    entry.check_unwind(call, abort, (), before=("read_regular(",))

    # A failed read consumes the unused editor. The input buffer stays live
    # while the editor and any requested store execute.
    body = Body(mir, r"^stage_replacement\(")
    original, replacement = (
        unique(re.findall(rf"debug {name} => (_\d+);", body.body), name)
        for name in ("input", "replacement")
    )
    discard, edit, store = ("std::mem::drop::<C>(", ">::call_once(", "store(")
    error = unique(re.findall(r"(_\d+) = move \(\(_3 as Err\).0: read_budget::ReadError\);", body.body), "read error")
    for target, drops, earlier, excluded in (
        (discard, (error,), (), (edit, store)),
        (edit, (original,), (), (discard, store)),
        (store, (replacement, original), (edit,), (discard,)),
    ):
        body.check_unwind(body.call(re.escape(target)), abort, drops, before=earlier, forbidden=excluded)


def response_retirement(mir, abort):
    # Verus checks the public entry's initial values and result. The compiled
    # unwind path still owns the frame and the walker during traversal.
    entry = Body(mir, r"^walk\(")
    walk, setup, operands = entry.site(r"::words\(", rf"::words\({PLACE}, {PLACE}, {PLACE}\)")
    walker = re.search(rf"{operands[1]} = &mut (_\d+);", " ".join(setup))[1]
    frame = operands[2]
    # Byte equality alone cannot show that the first callback borrows argv.
    args = re.search(rf"{frame} = Frame::<'_> \{{ args: {PLACE}, source: {PLACE} \}};", " ".join(setup))
    assert f"{args[1]} = Cow::<'_, [Vec<u8>]>::Borrowed(copy _1);" in setup
    assert f"{args[2]} = Option::<&[u8]>::None;" in setup
    entry.check_unwind(walk, abort, (walker,))
    traversal = Body(mir, r"^include::<impl .*>::words\(")
    local = re.search(r"(_\d+) = move _2;", " ".join(traversal.blocks["bb0"][1]))[1]
    for operation in (r"args_slice", r"::group", r"::edit", r"::fields", r"replace_word", r"::reject"):
        traversal.check_unwind(traversal.call(operation + r"\("), abort, (
            f"({local}.0: std::borrow::Cow<'_, [std::vec::Vec<u8>]>)",
        ))
    edit = Body(mir, r"^response::<impl .*>::edit\(_1: &mut Walker<")
    _, borrow, callback = edit.site(r"= one::<", rf"^(_\d+) = one::<.*, &mut F>\({PLACE}, {PLACE}\)")
    assert forwarded(borrow, callback[3], "_3")
    assert f"{callback[2]} = &mut ((*_1).3: F);" in borrow
    _, move, apply = edit.site(r"= apply_edit::<", rf"^_0 = apply_edit::<S>\({PLACE}, {PLACE}, {PLACE}, copy _4,")
    assert f"{apply[1]} = &((*_1).0: S);" in move
    assert f"{apply[2]} = &mut ((*_1).2: staged::InputFiles);" in move
    assert forwarded(move, apply[3], callback[1])

    # Check the actual label at descent and the hooks' capture after erasure.
    visit = Body(mir, r"^include::<impl .*>::visit\(")
    _, setup, stage_call = visit.site(r"::finish_child\(", rf"Walker::<S, F>::finish_child\(copy _1, {PLACE}, {PLACE}, {PLACE}\)")
    assert f"{stage_call[3]} = const <S as response::Syntax>::STAGED_NAME;" in setup
    descend, source, result = visit.site(r"::words\(", rf"^(_\d+) = .*::words\(copy _1, {PLACE}, {PLACE}\)")
    _, setup_path, path = visit.site(r"Vec::<u8>::as_slice\(", rf"^(_\d+) = Vec::<u8>::as_slice\({PLACE}\)")
    name = re.search(rf"{path[2]} = &(_\d+);", " ".join(setup_path))[1]
    visit.check_unwind(descend, abort, (name,))
    assert forwarded(setup, stage_call[1], name)
    source_ref = re.search(rf"{result[2]} = Frame::<'_> \{{ args: {PLACE}, source: {PLACE} \}};", " ".join(source))[2]
    assert f"{source_ref} = Option::<&[u8]>::Some(copy {path[1]});" in source
    _, _, branch = visit.site(r"Result<Option<Vec<Vec<u8>>>, Failure> as Try", rf"^(_\d+) = .*::branch\({PLACE}\)")
    assert branch[2] == result[1]
    revised = re.search(rf"(_\d+) = move \(\({branch[1]} as Continue\).0: .*?\);", " ".join(setup))[1]
    assert stage_call[2] == revised or forwarded(setup, stage_call[2], re.search(rf"(_\d+) = move {revised};", " ".join(setup))[1])
    stage = Body(mir, r"^response::<impl .*>::finish_child\(_1: &mut Walker<")
    entry = stage.blocks["bb0"][1]
    tag = re.search(r"(_\d+) = discriminant\(_3\);", " ".join(entry))[1]
    rewrite, reuse = re.fullmatch(rf"switchInt\(move {tag}\) -> \[1: (bb\d+), 0: (bb\d+), otherwise: bb\d+\];", entry[-1]).groups()
    assert re.search(r"(_\d+) = Option::<Vec<u8>>::None; _0 = .*::Ok\(move \1\);", " ".join(stage.blocks[reuse][1]))
    use, setup, words = stage.site(r"Vec::<Vec<u8>>::as_slice\(", rf"^(_\d+) = Vec::<Vec<u8>>::as_slice\({PLACE}\)")
    assert use == rewrite
    assert re.search(rf"(_\d+) = move \(\(_3 as Some\).0: .*?\); .*{words[2]} = &\1;", " ".join(setup))
    call, hooks, image = stage.site(r"= accepted_image::<", rf"accepted_image::<.*>\({PLACE}, {PLACE}, {PLACE}\)")
    assert image[1] == words[1] and re.search(RETURN, words.string)[1] == call
    for hook in image[2], image[3]:
        capture = re.search(rf"{hook} = \{{closure@[^}}]+\}} \{{ syntax: {PLACE} \}};", " ".join(hooks))
        assert f"{capture[1]} = &((*_1).0: S);" in stage.blocks[rewrite][1]
    _, _, store = stage.site(r"= store\(", rf"store\({PLACE}, copy _4, {PLACE}\)")
    assert f"{store[1]} = &mut (((*_1).2: staged::InputFiles).0: std::vec::Vec<std::fs::File>);" in stage.body
    Body(mir, r"^response::<impl .*>::finish_child::\{closure#0\}").returning(
        r"(_\d+) = no_retag copy \(\(\*_1\)\.0: &S\); (_\d+) = Vec::<u8>::as_slice\(copy _2\)",
        r"_0 = <S as Syntax>::can_encode\(copy _\d+, copy _\d+\)", abort=abort,
    )
    Body(mir, r"^response::<impl .*>::finish_child::\{closure#1\}").returning(
        r"(_\d+) = no_retag copy \(_1\.0: &S\); _0 = <S as Syntax>::encode\(copy \1, copy _2\)", abort=abort,
    )

    # The partial move drops syntax and the editor while owners are live.
    walker = r"Walker<S, F>"
    take = Body(mir, rf"^response::<impl .*>::into_files\(_1: {walker}\)")
    take.returning(
        r"_0 = move \(_1\.2: staged::InputFiles\); drop\(\(_1\.0: S\)\)",
        r"drop\(\(_1\.3: F\)\)",
    )
    take.check_unwind_edge(take.blocks["bb0"][1][-1], {}, abort, ("(_1.3: F)",))

    finish = Body(mir, rf"^response::<impl .*>::finish\(_1: {walker}, _2: Option<")
    detach = rf"Walker::<S, F>::into_files\((?:copy|move) _1\)"
    take, _, detached = finish.site(detach, rf"^(_\d+) = {detach} ->")
    finish.check_unwind(take, abort, ("_2",))
    send, moves, pair = finish.site(r"= finish_owners\(", rf"^_0 = finish_owners\((?:move|copy) {detached[1]}, {PLACE}\)")
    assert forwarded(moves, pair[1], "_2")
    finish.check_unwind(send, abort, (), before=("::into_files(",))

    owners = Body(mir, r"^finish_owners\(_1: InputFiles,")
    _, (*setup, branch) = owners.blocks["bb0"]
    discard, keep = (unique(successors(branch, owners.after(setup, {"_2": k})), owners.name) for k in (0, 1))
    release, _, retirement = owners.site(r"retire\(", r"retire\((?:copy|move) _1\)")
    assert release == discard, owners.name
    owners.check_unwind_edge(retirement.string, {}, abort, ())
    assert re.fullmatch(r"_0 = Option::<.*>::None;", owners.blocks[re.search(RETURN, retirement.string)[1]][1][0])
    args, pair, returned, _ = owners.blocks[keep][1]
    words = re.fullmatch(r"(_\d+) = move \(\(_2 as Some\)\.0: .*\);", args)[1]
    prepared = re.fullmatch(rf"(_\d+) = PreparedArgs \{{ args: (?:move|copy) {words}, inputs: (?:move|copy) _1 \}};", pair)[1]
    assert re.fullmatch(rf"_0 = Option::<.*>::Some\((?:copy|move) {prepared}\);", returned)



def command_registration(mir):
    # Conversion may change the global caller byte. Follow the original
    # snapshot and the returned iterator into the same builder.
    source = Body(mir, r"::command_from\(_1: &Tool,")
    _, _, saved = source.site("caller_state", r"(_\d+) = caller_state\(\)")
    _, _, files = source.site("Vec::<File>::new", r"(_\d+) = Vec::<File>::new\(\)")
    block, moves, args = source.site("::into_iter", rf"(_\d+) = .*::into_iter\({PLACE}\)")
    assert forwarded(moves, args[2], "_2") and list(source.at(block, before=("caller_state()",)))
    source.site("::assemble::", rf"_0 = .*::assemble::<.*>\(copy _1, copy {saved[1]}, move {files[1]}, move {args[1]}\)")
    Body(mir, r"::command\(_1: &Tool,").returning(
        r"_3 = caller_state\(\)",
        r"_4 = Option::<PreparedArgs>::None; _0 = .*::assemble_slice\(copy _1, move _3, copy _2, move _4\)",
    )
    prepared = Body(mir, r"::command_prepared\(_1: &Tool,")
    _, _, saved = prepared.site("caller_state", r"(_\d+) = caller_state\(\)")
    _, moves, words = prepared.site("::deref", rf"(_\d+) = .*::deref\({PLACE}\)")
    assert any(line.startswith(f"{words[2]} = &((*_1).5:") for line in moves)
    _, moves, call = prepared.site("::assemble_slice", rf"_0 = .*::assemble_slice\(copy _1, move {saved[1]}, copy {words[1]}, {PLACE}\)")
    assert forwarded(moves, call[1], "_2")

    # The proof keeps the File owners to run the child and retirement laws.
    # At erasure they must move into this Command's next pre_exec closure.
    body = Body(mir, r"::assemble\(_1: &Tool, _2: CallerState, _3: Vec<File>,")
    _, _, new = body.site(r"Command::new::", r"(_\d+) = Command::new::")
    _, moves, restore = body.site(r"::restore\(", rf"::restore\(copy _2, {PLACE}\)")
    assert f"{restore[1]} = &mut {new[1]};" in moves
    test, moves, empty = body.site(r"::is_empty\(", rf"(_\d+) = Vec::<File>::is_empty\({PLACE}\)")
    assert f"{empty[2]} = &_3;" in moves and list(body.at(test, before=("::restore(",)))
    _, moves, take = body.site(r"= callback\(", rf"(_\d+) = callback\({PLACE}\)")
    assert forwarded(moves, take[2], "_3")
    install, _, add = body.site("register_hook::<", rf"register_hook::<.*>\({PLACE}, move (_\d+)\)")
    assert f"{add[1]} = &mut {new[1]};" in moves and add[2] == take[1]
    assert re.search(RETURN, take.string)[1] == install
    decision = re.search(RETURN, empty.string)[1]
    args = body.call(r"::into_iter\(")
    assert list(body.at(args, before=("register_hook::<",), entry=(decision, {empty[1]: 0})))
    assert list(body.at(args, forbidden=("= callback(", "register_hook::<"), entry=(decision, {empty[1]: 1})))
    capture = Body(mir, r"^callback\(_1: Vec<File>")
    assert re.fullmatch(r"_0 = \{closure@[^}]+\} \{ files: move _1 \}; return;", " ".join(capture.blocks["bb0"][1]))
    Body(mir, r"^callback::\{closure#0\}\(_1: &\{closure@src/files/inheritance").returning(
        r"_3 = &\(\(\*_1\).0: std::vec::Vec<std::fs::File>\); _2 = <Vec<File> as Deref>::deref\(copy _3\)",
        r"_0 = enable\(copy _2\)",
    )


def check(path, abort):
    source = path.read_text()
    mir = re.findall(r"^fn ([^\n]+) \{\n(.*?)^}", source, re.M | re.S)
    # A direct FnMut call can hide a receiver change from the verifier.
    # Each invocation consumes one reborrow through FnOnce instead.
    for name, body in mir:
        assert "::call_mut(" not in body, name
    command_registration(mir)
    response_retirement(mir, abort)
    input_storage(mir, abort)
    io_payloads(mir, abort)
    staged_rewrite(mir, abort)
    reservation = Body(mir, r"^produce\(")
    reserve_block = reservation.call(r"= reservation::reserve\(")
    returned = reservation.call(r"^return;$")
    reservation_failure(reservation, reserve_block, returned, abort)
    reservation_forwarding(mir)
    terminal_retirement(mir, abort)
    spawn_boundary(mir, abort)
    returning_exec(mir, abort)
    supervised_parent(mir, abort)

    build, _, builder_call, arguments = once(reservation, "<B as FnOnce<", 1)
    call = builder_call.string
    _, statements, projection = reservation.site(
        r" = Staged::path\(", rf"^(_\d+) = Staged::path\({PLACE}\) ->"
    )
    borrow, receiver = projection.groups()
    owner = unique(
        (ref[1] for line in statements
         if (ref := re.fullmatch(rf"{receiver} = &\((_\d+)\.0: output::publication::Staged\);", line))),
        (reservation.name, "borrow of the built output path"),
    )
    assert re.search(RETURN, projection.string)[1] == build, projection.string
    accessor = Body(mir, r"^publication::<impl at .*>::path\(_1: &Staged\) -> &std::path::Path$")
    accessor.returning(
        r"_4 = &\(\(\*_1\).0: std::vec::Vec<u8>\); _3 = Vec::<u8>::as_slice\(move _4\)",
        r"_2 = <OsStr as OsStrExt>::from_bytes\(copy _3\)",
        r"_0 = std::path::Path::new::<OsStr>\(copy _2\)",
    )
    assert arguments == (borrow,), call
    assert f"debug reserved => {owner};" in reservation.body, reservation.name
    # The reached builder owns the original builder argument and borrows
    # the staged field from the successful reservation.
    reserve = reservation.blocks[reserve_block][1][-1]
    supplied = re.match(r"(_\d+) = ", reserve)[1]
    value = unique((m[1] for line in statements if
                    (m := re.fullmatch(rf"(_\d+) = move \(\({supplied} as Ok\)\.0: output::reservation::Reserved\);", line))),
                   reservation.name)
    assert forwarded(statements, owner, value) and forwarded(reservation.blocks[build][1], builder_call[2], "_2")
    drops = (*reservation_drops(owner), "_3")
    reservation.check_unwind(
        build, abort, drops, before=("reservation::reserve(",),
        forbidden=(RUN, "publish::<", ">>::call_once(", *(f"drop({place})" for place in drops)),
    )
    result = re.match(r"(_\d+) = ", call)[1]
    _, (*result_flags, discriminant, branch) = reservation.blocks[re.search(RETURN, call)[1]]
    assert all(re.fullmatch(r"_\d+ = const false;", line) for line in result_flags), result_flags
    tag = re.fullmatch(rf"(_\d+) = discriminant\({result}\);", discriminant)[1]
    failed = re.fullmatch(rf"switchInt\((?:copy|move) {tag}\) -> \[0: bb\d+, 1: (bb\d+), .*\];", branch)[1]
    _, (*moves, rejection) = reservation.blocks[failed]
    assert re.fullmatch(r"_\d+ = io::<.*>\(.*\) -> .*", rejection), rejection
    assert any("PublicationOperation::BuildProducerCommand;" in line for line in moves)
    resume, reply = reservation.retirement(re.search(RETURN, rejection)[1], owner)
    reservation.staging_report(resume, reply)
    editor_drop = "drop(_3)"
    failures = list(reservation.at(failed, forbidden=(editor_drop,)))
    assert failures, (reservation.name, "unreachable builder failure")
    for flags in failures:
        assert list(reservation.at(
            returned, before=(editor_drop,), forbidden=(RUN, "publish::<"),
            entry=(resume, flags),
        )), (reservation.name, "builder failure does not return after dropping the editor")

    run, statements, launch = reservation.site(r" = run_command\(", rf"^(_\d+) = run_command\({PLACE}, {PLACE}\)")
    assert any(re.fullmatch(rf"{launch[2]} = move \(\({result} as Ok\)\.0: std::process::Command\);", line)
               for line in statements), launch.string
    assert f"{launch[3]} = Option::<&File>::None;" in statements
    report = unique(re.findall(r"debug report => (_\d+);", reservation.body), reservation.name)
    check, allowed, refused = output_admission(reservation, report)
    assert check == re.search(RETURN, launch.string)[1]
    assert forwarded(reservation.blocks[check][1], report, launch[1])
    reservation.check_unwind(run, abort, drops)
    publish, moves, args = reservation.site(r"Reserved::publish::<", rf"Reserved::publish::<C>\({PLACE}, {PLACE}\)")
    assert allowed == publish and forwarded(moves, args[1], owner) and forwarded(moves, args[2], "_3")
    reservation.check_unwind(publish, abort, ())
    _, (*moves, _) = reservation.blocks[refused]
    staged, editor = (
        unique((m[1] for line in moves if (m := re.fullmatch(rf"(_\d+) = move {origin};", line))),
               (reservation.name, origin))
        for origin in (rf"\({owner}\.0: output::publication::Staged\)", "_3")
    )
    resume, reply = reservation.retirement(refused, owner)
    reservation.check_unwind(refused, abort, (editor, staged, report), before=(RUN,))
    reservation.check_unwind(resume, abort, (reply, staged, report), before=(RUN,))
    for ty, held in (("C", editor), ("Staged", staged)):
        _, (*moves, drop) = reservation.blocks[resume]
        operand = re.fullmatch(rf"_\d+ = std::mem::drop::<{ty}>\({PLACE}\) -> .*", drop)[1]
        assert operand == held or f"{operand} = move {held};" in moves, drop
        resume = re.search(RETURN, drop)[1]
    _, (*moves, _) = reservation.blocks[resume]
    result = unique((line for line in moves if "::ProducerReturned(" in line), reservation.name)
    operand = re.search(rf"::ProducerReturned\({PLACE}\);", result)[1]
    assert operand == report or f"{operand} = move {report};" in moves
    reservation.staging_report(resume, reply)

    completion_owners(mir, abort)
    close = Body(mir, r"^close_stage\(_1: TempDir\)")
    assert close.call(r"_0 = TempDir::close\((?:copy|move) _1\)") == "bb0", close.name

    byte_rewrite_dispatch(mir, abort)
    for signature, call, drops in (
        (r"::rewrite_text\(_1: GeneratedFile,", r"\bgenerated::<impl GeneratedFile>::edit::<", ()),
        (r"::rewrite_text::\{closure#0\}\(", r"::rewrite::<", ()),
        (r"::edit_file\(_1: F,", r"= one::<&mut Storage<F>, R, C>\(", ("_5",)),
        (r"^one\(_1: impl FnOnce\(A\) -> R,", r"\bFnOnce<.*>>::call_once\(", ()),
        (r"::publish\(_1: PendingOutput,", r"\bReserved::publish::<", ()),
        (r"::publish\(_1: Reserved,", r"\bpublication::publish::<", ("reserved",)),
        (r"^output::publish\(", r"\bproduce::<", ()),
    ):
        boundary(mir, abort, signature, call, drops)
    admission_dispatch(mir, abort)
    publication_retirement(mir, abort)
    elf_plan_admission(mir)
    direct_producer_admission(mir, abort)
    direct_file_retirement(mir, abort)
    print(f"{path.name}: exec handoff, child dispatch, parent signal unwind, terminal retirement, reservation, builder, editor, direct file and publication cleanup laws hold")


def admission_dispatch(mir, abort):
    body = Body(mir, r"^checked::edit_checked\(_1: &File, _2: u64, _3: C\)")
    admit, lines, call = body.site(
        r"admission::admit\(", rf"(_\d+) = admission::admit\(copy _1, {PLACE}\)"
    )
    assert f"{call[2]} = Option::<u64>::Some(copy _2);" in lines, call.string
    observed, branch = call[1], re.search(RETURN, call.string)[1]
    invoke, lines, call = body.site(r"::edit_file::<", rf"::edit_file::<.*>\(copy _1, copy (_\d+), {PLACE}\)")
    assert f"{call[1]} = copy (({observed} as Ok).0: u64);" in lines and forwarded(lines, call[2], "_3"), call.string
    discard, lines, call = body.site(r"std::mem::drop::<C>\(", rf"std::mem::drop::<C>\({PLACE}\)")
    assert forwarded(lines, call[1], "_3"), call.string
    error = unique((m[1] for line in lines if (m := re.match(rf"(_\d+) = move \(\({observed} as Err\)", line))), call.string)
    for tag, target, drops in ((0, invoke, ()), (1, discard, (error,))):
        assert list(body.at(target, entry=(branch, {observed: tag}))), body.name
        assert not list(body.at(target, entry=(branch, {observed: 1 - tag}))), body.name
        body.check_unwind(target, abort, drops, before=("admission::admit(",))
    body.check_unwind(admit, abort, ("_3",))


def byte_rewrite_dispatch(mir, abort):
    body = Body(mir, r"::rewrite\(_1: &mut Storage<&File>,")
    # The full snapshot and replacement use the same range operations
    # as section edits. Require the original artifact at all four calls.
    for call in ("check_edit_mode", "resize", "write"):
        body.call(rf"::{call}\(copy _1[,)]")
    sample, statements, snapshot = body.site(
        r"::read\(", rf"(?P<result>_\d+) = .+::read\(copy _1, const 0_u64, {PLACE}\)",
    )
    assert f"{snapshot[2]} = copy ((*_1).1: u64);" in statements, (body.name, "wrong snapshot length")
    assert list(body.at(sample, before=("::check_edit_mode(",))), (body.name, "snapshot before mode")
    for method, native, arguments in (
        ("check_edit_mode", "check_mode", ""),
        ("read", "read_owned", ", copy _2, copy _3"),
        ("resize", "File::set_len", ", copy _2"),
        ("write", "<File as FileExt>::write_all_at", ", copy _3, copy _2"),
    ):
        driver = Body(mir, rf"^(?:storage|rewrite)::<impl .*>::{method}\(_1: &mut Storage<&File>")
        pattern = re.escape(native)
        use, lines, call = driver.site(pattern + r"\(", rf"{pattern}\({PLACE}{arguments}\)")
        assert f"{call[1]} = no_retag copy ((*_1).0: &std::fs::File);" in lines, (method, "wrong descriptor")
        if method in ("resize", "write"):
            gate = "::check_edit_mode(copy _1)"
            _, _, result = driver.site(re.escape(gate), r"^(_\d+) = ")
            returned = re.search(RETURN, result.string)[1]
            assert list(driver.at(use, before=(gate,))), (method, "mutation before flag check")
            assert not list(driver.at(use, entry=(returned, {result[1]: 1}))), (method, "mutation after rejection")
    invoke, _, callback = body.site(r"\bone::<", rf"one::<&\[u8\], .*?, C>\({PLACE}, {PLACE}\)")
    buffer = unique(re.findall(rf"(_\d+) = move \(\({snapshot['result']} as Ok\)\.0: std::vec::Vec<u8>\);", body.body), body.name)
    owner = unique(re.findall(rf"(_\d+) = move {buffer};", body.body), body.name)
    address = unique(re.findall(rf"(_\d+) = &{owner};", body.body), body.name)
    assert callback[1] == "_2" or f"{callback[1]} = move _2;" in body.body, (body.name, "wrong editor")
    assert f"{callback[2]} = Vec::<u8>::as_slice(move {address})" in body.body
    assert ">::call_once(" not in body.body
    body.check_unwind(invoke, abort, (owner,), before=("::read(",), forbidden=("::resize(", "::write("))
    retire, statements, call = body.site(r"std::mem::drop::<C>\(", rf"std::mem::drop::<C>\({PLACE}\)")
    assert call[1] == "_2" or f"{call[1]} = move _2;" in statements, (body.name, "wrong unused editor")
    error = unique((m[1] for line in statements if
                    (m := re.match(r"(_\d+) = move \(\(_\d+ as Err\)\.0:", line))), body.name)
    body.check_unwind(retire, abort, (error,))
    body.check_unwind(body.call(r"::check_edit_mode\("), abort, ("_2",))
    body.check_unwind(sample, abort, ("_2",))
    for operation in (r"::check_edit_mode\(", r"::read\("):
        _, _, result = body.site(operation, r"^(_\d+) = ")
        returned = re.search(RETURN, result.string)[1]
        rejected = (returned, {result[1]: 1})
        assert list(body.at(retire, entry=rejected)), (body.name, "missing retirement", operation)
        assert not list(body.at(invoke, entry=rejected)), (body.name, "callback after rejection", operation)
        assert not list(body.at(sample, entry=rejected)), (body.name, "snapshot after rejection", operation)
        assert list(body.at(invoke, before=(result.string,))), (body.name, "callback before admission", operation)


def elf_plan_admission(mir):
    edit = Body(mir, r"^edit_elf_sections_with_versions\(")
    for gate, effect in (("::check_edit_mode(", "table_driver::admit::<"),
                         ("elf::prepare(", " = edit::<")):
        _, _, reply = edit.site(re.escape(gate), r"^(_\d+) = ")
        requested = edit.call(re.escape(effect))
        assert list(edit.at(requested, before=(gate,))), (edit.name, effect)
        returned = re.search(RETURN, reply.string)[1]
        assert not list(edit.at(requested, entry=(returned, {reply[1]: 1}))), (edit.name, gate)

    # Carry the output borrow through inspection, then pass the caller's
    # name and the admitted table to the image-independent selector.
    start = "table_driver::admit::<"
    _, lines, call = edit.site(re.escape(start), r"^(_\d+) = .+>\(copy _1, move (_\d+),")
    assert forwarded(lines, call[2], "_3")
    _, _, plan = edit.site(r"elf::prepare\(", rf"^(_\d+) = elf::prepare\(copy _2, copy {call[1]}\)")
    _, _, branch = edit.site(rf"as Try>::branch\((?:move|copy) {plan[1]}\)", r"^(_\d+) = ")
    _, lines, apply = edit.site(r" = edit::<", rf"^(_\d+) = .+>\(copy _1, copy (_\d+), {PLACE}\)")
    assert f"{apply[2]} = &mut _4;" in lines
    selected = apply[3]
    for line in reversed(lines):
        if move := re.fullmatch(rf"{selected} = move (_\d+);", line):
            selected = move[1]
    assert f"{selected} = move (({branch[1]} as Continue).0: artifact::elf::Plan);" in lines
    returned = re.search(RETURN, apply.string)[1]
    assert apply[1] == "_0" or f"_0 = move {apply[1]};" in edit.blocks[returned][1]

    # A mode rejection retires the editor then the policy. Otherwise
    # admission gets that policy and either calls it or drops it on return.
    assert list(edit.at(edit.call(r"^drop\(_3\)"), before=("drop(_4)",), forbidden=(start,)))
    assert {seen for _, seen in edit.paths(edit.call("^return;"), (start, "drop(_3)"))} == {
        frozenset((start,)), frozenset(("drop(_3)",)),
    }

    admission = Body(mir, r"^table_driver::admit\(")
    invoke = "::call_once("
    _, lines, call = admission.site(re.escape(invoke), r"::call_once\(move (_\d+),")
    assert forwarded(lines, call[1], "_2")
    assert {seen for _, seen in admission.paths(admission.call("^return;"), (invoke, "drop(_2)"))} == {
        frozenset((invoke,)), frozenset(("drop(_2)",)),
    }


def direct_file_retirement(mir, abort):
    # Tie the two Rust owners at the handoff to the open result and the
    # original editor. Check *all* returning paths, including refusal.
    Body(mir, r"::new\(_1: (?:std::path::)?PathBuf\) -> Result<GeneratedFile,").returning(
        r"_0 = GeneratedFile::capture\(copy _1\)", abort=abort)
    Body(mir, r"::edit\(_1: GeneratedFile,").returning(
        r"_0 = edit_fresh::<.*>\(copy _1, copy _2\)", abort=abort)
    fresh = Body(mir, r"^edit_fresh\(")
    opened = Body(mir, r"^edit_opened\(")
    checked_editor(opened, abort, "_2", "_3", "_4")
    _, _, opening = fresh.site(r"::open_generated\(", rf"^(_\d+) = .*::open_generated\({PLACE}\)")
    source = f"((({opening[1]} as Ok).0: (std::fs::File, file_identity::Entry)).0: std::fs::File)"
    _, _, inspect = fresh.site(r"::observe::<", r"^(_\d+) = ")
    fresh.check_unwind(fresh.call(r"edit_opened::<"), abort, (inspect[1], "(_1.0: std::path::PathBuf)"))
    for body, routes in (
        (fresh, {"discard", "fail discard", "open retire discard", "open handoff"}),
        (opened, {"edit retire", "edit close", "edit lookup retire", "edit lookup unlink retire"}),
    ):
        seen = set()
        pending = [("bb0", {}, ())]
        while pending:
            block, flags, trace = pending.pop()
            cleanup, (*moves, exit) = body.blocks[block]
            assert not cleanup
            flags = body.after(moves, flags)
            if exit == opening.string:
                entry = re.search(RETURN, exit)[1]
                pending.extend((entry, {**flags, opening[1]: i}, (*trace, event))
                               for i, event in enumerate(("open", "fail")))
                continue
            if call := re.search(rf"edit_opened::<C>\({PLACE}, {PLACE}, {PLACE}, {PLACE}\)", exit):
                assert call[1] == opening[2] and forwarded(moves, call[2], source)
                entry = f"((({opening[1]} as Ok).0: (std::fs::File, file_identity::Entry)).1: file_identity::Entry)"
                assert f"{call[3]} = copy {entry};" in moves and forwarded(moves, call[4], "_2")
                trace += ("handoff",)
            elif call := re.search(rf"std::mem::drop::<C>\({PLACE}\)", exit):
                assert body is fresh and forwarded(moves, call[1], "_2")
                trace += ("discard",)
            elif call := re.search(rf"::(close_output|retire_file)\({PLACE}\)", exit):
                assert forwarded(moves, call[2], source if body is fresh else "_2")
                trace += ("close" if call[1] == "close_output" else "retire",)
            elif "::edit_checked::<C>(" in exit:
                trace += ("edit",)
            elif call := re.search(rf"::unlink_output\(copy _1, {PLACE}\)", exit):
                assert f"{call[1]} = &_2;" in moves
                trace += ("unlink",)
            elif "::output_metadata(copy _1)" in exit:
                trace += ("lookup",)
            if implicit := re.match(DROP, exit):
                assert body is fresh and implicit[1] in ("(_1.0: std::path::PathBuf)", inspect[1]), exit
            if exit == "return;":
                seen.add(" ".join(trace))
            if re.fullmatch(LOCAL, exit):
                flags = body.after((exit,), flags)
            pending.extend((child, flags, trace) for child in successors(exit, flags))
        assert seen == routes, (body.name, seen)


def direct_producer_admission(mir, abort):
    body = Body(mir, r"^edit_output\(")
    path, file = (unique(re.findall(rf"debug {name} => (_\d+);", body.body), name) for name in ("path", "file"))
    new, moves, sample = body.site(r"GeneratedFile::new\(", rf"^(_\d+) = GeneratedFile::new\({PLACE}\)")
    assert forwarded(moves, sample[2], path)
    body.check_unwind(new, abort, ("_3", "_1"))
    run, moves, launch = body.site(r" = run_command\(", rf"^(_\d+) = run_command\({PLACE}, {PLACE}\)")
    _, _, branch = body.site(r"as Try>::branch\(", rf"^(_\d+) = .*as Try>::branch\({PLACE}\)")
    assert branch[2] == sample[1] and forwarded(moves, launch[2], "_1")
    restored = unique((line.split()[0] for line in moves if
                       f" = move (({branch[1]} as Continue).0: files::generated::edit::GeneratedFile);" in line), body.name)
    assert forwarded(moves, file, restored) and f"{launch[3]} = Option::<&File>::None;" in moves
    body.check_unwind(run, abort, (file, "_3"), before=("GeneratedFile::new(",), forbidden=("::from_residual(",))
    resume, moves, handoff = body.site(r"edit_produced::<", rf"^_0 = edit_produced::<.*>\({PLACE}, {PLACE}, {PLACE}\)")
    assert resume == re.search(RETURN, launch.string)[1]
    assert all(forwarded(moves, operand, source)
               for operand, source in zip(handoff.groups(), (file, launch[1], "_3"), strict=True))
    body.check_unwind(resume, abort, ())

    admitted = Body(mir, r"^edit_produced\(")
    check, allowed, refused = output_admission(admitted, "_2")
    edit, moves, args = admitted.site(r"edit_fresh::<", rf"edit_fresh::<C>\({PLACE}, {PLACE}\)")
    assert check == "bb0" and allowed == edit and forwarded(moves, args[1], "_1") and forwarded(moves, args[2], "_3")
    admitted.check_unwind(edit, abort, ())
    discard, moves, drop = admitted.site(r"std::mem::drop::<C>", rf"std::mem::drop::<C>\({PLACE}\)")
    assert refused == discard and forwarded(moves, drop[1], "_3")
    admitted.check_unwind(discard, abort, ("_2", "_1"))
    _, moves = admitted.blocks[re.search(RETURN, drop.string)[1]]
    formed = unique((line for line in moves if "::ProducerReturned(" in line), admitted.name)
    assert forwarded(moves, re.search(rf"::ProducerReturned\({PLACE}\);", formed)[1], "_2")

    # A failed preflight consumes the editor before releasing the command.
    failed = re.search(RETURN, sample.string)[1], {**unique(body.at(new), new), sample[1]: 1}
    forbidden = (" = run_command(", "edit_produced::<")
    assert list(body.at(body.call(r"^drop\(_1\)"), before=("drop(_3)",), forbidden=forbidden, entry=failed))
    assert list(body.at(body.call(r"^return;"), before=("drop(_3)", "drop(_1)"), forbidden=forbidden, entry=failed))


if __name__ == "__main__":
    unwind, abort = map(Path, sys.argv[1:])
    check(unwind, False)
    check(abort, True)
