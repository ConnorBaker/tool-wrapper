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
DIRECTORY_CLOSE = r"<impl FnOnce\(A::Directory\) -> Result<\(\), A::Error> as FnOnce<.*>>::call_once"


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

    def retirement(self, block, owner, operation):
        cleanup, (*statements, call) = self.blocks[block]
        assert not cleanup, (self.name, block)
        temp, field = unique(
            (match.groups() for line in statements
             if (match := re.fullmatch(rf"(_\d+) = move \(({owner})\.2: .*\);", line))),
            (self.name, "move of retained staging directory"),
        )
        if operation == DIRECTORY_CLOSE:
            actual = re.fullmatch(rf"(_\d+) = {operation}\({PLACE}, {PLACE}\) -> .*", call)
            assert actual and f"{actual[2]} = move _7;" in statements, (self.name, call)
            assert f"{actual[3]} = (move {temp},);" in statements, (self.name, field, call)
        else:
            actual = re.fullmatch(rf"(_\d+) = {operation}\(move {temp}\) -> .*", call)
            assert actual, (self.name, field, call)
        resume = re.search(RETURN, call)[1]
        return resume, actual[1]

    def staging_report(self, block, reply):
        # Report constructors are checked in the shared publication driver.
        # Follow the result of retiring the directory into that constructor.
        for _ in range(len(self.blocks)):
            cleanup, (*statements, call) = self.blocks[block]
            assert not cleanup, (self.name, block)
            for line in statements:
                if move := re.fullmatch(rf"(_\d+) = (?:move|copy) {reply};", line):
                    reply = move[1]
            if re.fullmatch(rf"_\d+ = remove_attempt::<.*>\({PLACE}, (?:copy|move) {reply}\) -> .*", call):
                return
            assert re.fullmatch(rf"_\d+ = reported::<.*>\({PLACE}\) -> .*", call), (self.name, block, call)
            block = re.search(RETURN, call)[1]
        raise AssertionError((self.name, "retirement report discarded", block, reply))


def reservation_drops(owner):
    return (
        f"({owner}.0: output::publication::Staged<<A as output::reservation::Reservation>::Path>)",
        f"({owner}.2: <A as output::reservation::Reservation>::Directory)",
    )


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
    for method, driver in (("wait", "waiting::poll"), ("poll", "probe"), ("reap", "reap")):
        Body(mir, child.format(method)).returning(
            rf"(_\d+) = {handle} _0 = {driver}\(copy \1\)", abort=abort)
    Body(mir, child.format("forward")).returning(
        rf"(_\d+) = {handle} _5 = child_pid\(copy \1\)",
        r"(_\d+) = copy \(_3\.0: rustix::process::Signal\); _\d+ = forwarding::send\(move _5, copy _2, move \1\)",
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
    block_signal = "block::<LinuxSignalIo>("
    block_call = re.escape(block_signal)
    block, _, observed = preparation.site(block_call, rf"^(_\d+) = {block_call}copy _\d+, copy _4\) ->")
    bridge, lines, setup = preparation.site(
        r"run_blocked\(", r"^_0 = run_blocked\(copy _1, copy _2, copy (_\d+), copy _4\) ->"
    )
    saved = unique((line for line in lines if f"({observed[1]} as Ok)" in line), observed.string)
    values = re.match(r"(_\d+) = ", saved)[1]
    fields = re.fullmatch(
        rf"{setup[1]} = ChildSetup::.* \{{ parent: copy _3, mask: copy (_\d+), action: copy (_\d+) \}};", lines[-1]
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
    install = driver.call(r"process::linux::install\(copy _1, copy _3\)")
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

    restore, lines, ordinary = driver.site(
        r"ChildSetup::<.*>::restore::<LinuxSignalIo>\(",
        rf"::restore::<LinuxSignalIo>\({PLACE}, copy _\d+\)",
    )
    assert f"{ordinary[1]} = &_3;" in lines, ordinary.string
    outcome = unique(re.findall(r"debug outcome => (_\d+);", driver.body), "primary outcome owner")
    driver.check_unwind(restore, abort, (outcome, guard))
    normal, lines, disarm = driver.site(r"forget::<RestoreOnUnwind", rf"forget::<RestoreOnUnwind<'_>>\({PLACE}\)")
    assert re.search(RETURN, ordinary.string)[1] == normal and forwarded(lines, disarm[1], guard)
    assert list(driver.at(normal, before=("::restore::<LinuxSignalIo>(",)))
    assert not any(not cleanup and re.match(rf"drop\({guard}\)", lines[-1])
                   for cleanup, lines in driver.blocks.values())

    guard_drop = Body(mir, r"::drop\(_1: &mut RestoreOnUnwind<'_>\)")
    restoring, lines, call = guard_drop.site(r"::restore::<LinuxSignalIo>\(", rf"::restore::<LinuxSignalIo>\({PLACE}, {PLACE}\)")
    assert restoring == "bb0"
    assert any(line.startswith(f"{call[1]} = no_retag copy ((*_1).0: &") for line in lines)
    guard_drop.check_unwind_edge(call.string, {}, abort, ())


def boundary(mir, abort, signature, call, drops=(), *, file=False):
    body = Body(mir, signature)
    target = body.call(call)
    _, (*statements, exit) = body.blocks[target]
    if signature.startswith((r"^rewrite::borrowed\(", r"::rewrite\(_1: &mut Storage")):
        # Every direct byte callback must pass through the checked receipt.
        assert ">::call_once(" not in body.body, (body.name, "unrecorded rewrite callback")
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
    elif drops == ("path",):
        # The direct producer borrows the resolved output path and takes
        # the original command and editor. Only the path remains on unwind.
        path = unique(re.findall(r"debug path => (_\d+);", body.body), body.name)
        args = re.search(rf", run_command, {PLACE}, {PLACE}, {PLACE}\) ->", exit)
        assert args and f"{args[2]} = &{path};" in statements, exit
        for operand, argument in ((args[1], "_1"), (args[3], "_3")):
            assert forwarded(statements, operand, argument), exit
        drops = (path,)
    elif drops in (("reserved",), ("pending",)):
        if drops == ("reserved",):
            owner = unique(
                (
                    name
                    for name in re.findall(r"debug reserved => (_\d+);", body.body)
                    if any(re.search(rf" = &(?:\({name}\.|{name};)", line) for line in statements)
                ),
                (body.name, "publication reservation"),
            )
            operation = DIRECTORY_CLOSE
            drops = (*reservation_drops(owner), "_7")
        else:
            owner = "(_1.0: output::reservation::Reserved<std::path::PathBuf, tempfile::TempDir>)"
            operation = "close_stage"
            drops = (
                f"({owner}.0: output::publication::Staged<std::path::PathBuf>)",
                f"({owner}.2: tempfile::TempDir)",
            )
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
        resume, reply = body.retirement(re.search(RETURN, drop)[1], re.escape(owner), operation)
        body.staging_report(resume, reply)

    body.check_unwind(target, abort, drops)


PUBLICATION = r"^publication::publish\(_1: &mut I"


def publication_retirement(mir, abort):
    native = Body(mir, r"::retire\(_1: &mut Filesystem, _2: File\)")
    native.returning(r"_\d+ = (?:installed_open::)?retire_file\((?:copy|move) _2\)", abort=abort)
    close = Body(mir, r"^(?:installed_open::)?retire_file\(_1: File\)")
    close.returning(r"_\d+ = (?:installed_open::)?drop_file\((?:copy|move) _1\)", abort=abort)
    drop = Body(mir, r"^(?:installed_open::)?drop_file\(_1: File\)")
    drop.returning(r"_\d+ = std::mem::drop::<File>\((?:copy|move) _1\)", abort=abort)

    publication = Body(mir, PUBLICATION)
    assert "debug editor => _4;" in publication.body, publication.name
    returned = publication.call(r"^return;$")
    assert list(publication.at(returned, forbidden=("drop(_4)", "std::mem::drop::<C>(")))
    stat, edit, retire = (f"<I as Publication<P, H, C, E>>::{operation}("
                          for operation in ("stat", "edit", "retire"))

    # An unused editor leaves the body with the checked report. If a file was
    # acquired, its actual retire call precedes the handoff to the caller.
    inspected = set()
    for block, (cleanup, lines) in publication.blocks.items():
        if cleanup:
            continue
        for line in lines:
            if some := re.fullmatch(rf"_\d+ = Option::<C>::Some\({PLACE}\);", line):
                assert some[1] == "_4" or f"{some[1]} = move _4;" in lines, (publication.name, line)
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
    owners = ("_7", "_6", "_5")
    assert all(f"debug {name} => {owner};" in body.body
               for name, owner in zip(("close", "editor", "build"), owners))
    assert reserve == "bb0", (body.name, reserve)
    _, (*initial, call) = body.blocks[reserve]
    drop_flag = r"_\d+ = const (?:true|false);"
    assert all(re.fullmatch(drop_flag, line) for line in initial), (body.name, initial)
    supplied = re.fullmatch(r"(_\d+) = reservation::reserve::<A>\(copy _1, copy _4\) -> .*", call)[1]
    flags = body.after(initial, {})
    body.check_unwind_edge(call, flags, abort, owners)

    _, (discriminant, select) = body.blocks[re.search(RETURN, call)[1]]
    tag = re.fullmatch(rf"(_\d+) = discriminant\({supplied}\);", discriminant)[1]
    failed = re.fullmatch(rf"switchInt\((?:copy|move) {tag}\) -> \[0: bb\d+, 1: (bb\d+), .+\];", select)[1]

    # The verified constructor turns the original reservation error into a
    # NoOwner report before the unused close operation, editor and builder retire.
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
    assert allowed == retire and moves[-1] == f"{drop[1]} = move {report};"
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
    output = Body(mir, r"^output::publish\(")
    _, statements, captures = output.site(
        r"reservation::produce::<",
        rf"^_0 = reservation::produce::<.*>\(copy _\d+, copy _\d+, run_command, copy _\d+, {PLACE}, {PLACE}, close_stage\) ->",
    )
    build, editor = captures.groups()
    assert any(re.fullmatch(rf"{build} = {{closure@.*}} {{ command: move _2 }};", line) for line in statements), (output.name, build)
    assert editor == "_3" or f"{editor} = move _3;" in statements, (output.name, editor)
    assert output.blocks[re.search(RETURN, captures.string)[1]] == (False, ["return;"]), output.name


RUN = "as FnOnce<(Cmd, Option<&Lease>)>"


def run_output(body, receiver):
    block, moves, launch, (command, lease) = once(body, re.escape(RUN), 2)
    assert launch[2] == receiver and f"{lease} = Option::<&Lease>::None;" in moves
    return block, moves, launch, command


def spawn_boundary(mir, abort):
    # The guard observes a modeled command under Verus. Check what the
    # installed launcher passes to std and how it retires a placeholder.
    Body(mir, r"^process::linux::spawn\(_1: &mut Command,").site(r"stdio::spawn\(", r"stdio::spawn\(copy _1\)")
    Body(mir, r"^stdio::spawn\(_1: &mut Command\)").returning(
        r"_0 = protect\(copy _1, const 0_u32\)", abort=abort)
    guard = Body(mir, r"^protect\(_1: &mut Command, _2: u32\)")
    _, _, spawn = guard.site(r"spawn_at_boundary\(", r"(_\d+) = spawn_at_boundary\(copy _1\)")
    returned = guard.blocks[re.search(RETURN, spawn.string)[1]][1]
    assert returned[0] == f"_0 = move {spawn[1]};", returned
    Body(mir, r"^spawn_at_boundary\(_1: &mut Command\)").returning(
        r"_0 = Command::spawn\(copy _1\)", abort=abort)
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
    # The real entry must give the shared session the entire argv, no
    # enclosing file, the original limits, grammar and editor, and no owners.
    entry = Body(mir, r"^response::walk\(")
    session, statements, call = entry.site(r"= session::<", rf"^_0 = session::<.*>\({PLACE}, {PLACE}, {PLACE}\)")
    walker, frame, depth = call.groups()
    build = unique((line for line in statements if line.startswith(f"{walker} = Walker::<")), entry.name)
    syntax, budget, files, editor = re.search(
        rf"syntax: {PLACE}, remaining: {PLACE}, files: {PLACE}, editor: {PLACE} \}};", build).groups()
    # With unwinding rustc stages the two generic values in drop-flagged locals.
    drop_flags = r"(?:_\d+ = const (?:true|false); )*"
    move_syntax = "" if syntax == "_2" else f"{syntax} = move _2; "
    move_editor = "" if editor == "_4" else f"{editor} = move _4; "
    entry.returning(
        drop_flags + rf"{depth} = copy \(_3\.0: u8\); {move_syntax}{budget} = copy \(_3\.1: usize\); "
        rf"{files} = <Owners<File> as std::default::Default>::default\(\)",
        drop_flags + move_editor + re.escape(build) +
        r" (_\d+) = Cow::<'_, \[Vec<u8>\]>::Borrowed\(copy _1\); (_\d+) = Option::<Vec<u8>>::None; "
        rf"{frame} = Frame::<'_> \{{ args: move \1, source: move \2 \}}; " + re.escape(call[0]),
    )
    entry.check_unwind(session, abort, ())
    edit = Body(mir, r"^response::<impl .*>::edit\(_1: &mut Walker<")
    _, borrow, callback = edit.site(r"= one::<", rf"^(_\d+) = one::<.*, &mut F>\({PLACE}, {PLACE}\)")
    assert forwarded(borrow, callback[3], "_4")
    assert f"{callback[2]} = &mut ((*_1).3: F);" in borrow
    _, move, apply = edit.site(r"= apply_edit::<", rf"^_0 = apply_edit::<.*>\({PLACE}, {PLACE}, copy _5,")
    assert f"{apply[1]} = &mut ((*_1).2: staged::Owners<std::fs::File>);" in move
    assert forwarded(move, apply[2], callback[1])

    # The walker sends its retained owners and exactly this child's final
    # arguments to the shared staging driver. Both hooks borrow its syntax.
    stage = Body(mir, r"^response::<impl .*>::stage\(_1: &mut Walker<")
    _, setup, words = stage.site(r"= args_slice\(", rf"^(_\d+) = args_slice\({PLACE}\)")
    call, hooks, operands = stage.site(r"= stage_encoded::<", rf"stage_encoded::<.*>\({', '.join([PLACE] * 5)}\)")
    assert re.search(rf"{words[2]} = &\(_2\.0: std::borrow::Cow<", " ".join(setup))
    assert f"{operands[1]} = &mut ((*_1).2: staged::Owners<std::fs::File>);" in setup
    assert f"{operands[2]} = const <S as response::Syntax>::STAGED_NAME;" in setup
    assert operands[3] == words[1] and re.search(RETURN, words.string)[1] == call
    for hook in operands[4], operands[5]:
        capture = re.search(rf"{hook} = \{{closure@[^}}]+\}} \{{ self: {PLACE} \}};", " ".join(hooks))
        assert f"{capture[1]} = &((*_1).0: S);" in hooks
    Body(mir, r"^response::<impl .*>::stage::\{closure#0\}").returning(
        r"(_\d+) = no_retag copy \(\(\*_1\)\.0: &S\); (_\d+) = <Vec<u8> as Deref>::deref\(copy _2\)",
        r"_0 = <S as Syntax>::can_encode\(copy _\d+, copy _\d+\)", abort=abort,
    )
    Body(mir, r"^response::<impl .*>::stage::\{closure#1\}").returning(
        r"(_\d+) = no_retag copy \(_1\.0: &S\); _0 = <S as Syntax>::encode\(copy \1, copy _2\)", abort=abort,
    )

    # The partial move drops syntax and the editor while owners are live.
    walker = r"Walker<S, F>"
    take = Body(mir, rf"^response::<impl .*>::into_files\(_1: {walker}\)")
    take.returning(
        r"_0 = move \(_1\.2: staged::Owners<.*>\); drop\(\(_1\.0: S\)\)",
        r"drop\(\(_1\.3: F\)\)",
    )
    take.check_unwind_edge(take.blocks["bb0"][1][-1], {}, abort, ("(_1.3: F)",))

    finish = Body(mir, rf"^response::<impl .*>::finish\(_1: {walker}, _2: Option<")
    detach = rf"response::<impl {walker}>::into_files\((?:copy|move) _1\)"
    take, _, detached = finish.site(detach, rf"^(_\d+) = {detach} ->")
    finish.check_unwind(take, abort, ("_2",))
    send, moves, pair = finish.site(r"= finish_owners\(", rf"^_0 = finish_owners\((?:move|copy) {detached[1]}, {PLACE}\)")
    assert forwarded(moves, pair[1], "_2")
    finish.check_unwind(send, abort, (), before=("::into_files(",))

    owners = Body(mir, r"^finish_owners\(_1: Owners<")
    _, (*setup, branch) = owners.blocks["bb0"]
    discard, keep = (unique(successors(branch, owners.after(setup, {"_2": k})), owners.name) for k in (0, 1))
    release, _, retirement = owners.site(r"retire\(", r"retire\((?:copy|move) _1\)")
    assert release == discard, owners.name
    owners.check_unwind_edge(retirement.string, {}, abort, ())
    assert re.fullmatch(r"_0 = Option::<.*>::None;", owners.blocks[re.search(RETURN, retirement.string)[1]][1][0])
    args, pair, returned, _ = owners.blocks[keep][1]
    words = re.fullmatch(r"(_\d+) = move \(\(_2 as Some\)\.0: .*\);", args)[1]
    prepared = re.fullmatch(rf"(_\d+) = tool::PreparedArgs::<.*> \{{ args: (?:move|copy) {words}, inputs: (?:move|copy) _1 \}};", pair)[1]
    assert re.fullmatch(rf"_0 = Option::<.*>::Some\((?:copy|move) {prepared}\);", returned)



def check(path, abort):
    source = path.read_text()
    mir = re.findall(r"^fn ([^\n]+) \{\n(.*?)^}", source, re.M | re.S)
    # A direct FnMut call can hide a receiver change from the verifier.
    # Each invocation consumes one reborrow through FnOnce instead.
    for name, body in mir:
        assert "::call_mut(" not in body, name
    response_retirement(mir, abort)
    input_storage(mir, abort)
    io_payloads(mir, abort)
    staged_rewrite(mir, abort)
    reservation = Body(mir, r"^reservation::produce\(")
    reserve_block = reservation.call(r"= reservation::reserve::<A>\(")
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
        r" = Staged::<.*>::path\(", rf"^(_\d+) = Staged::<.*>::path\({PLACE}\) ->"
    )
    borrow, receiver = projection.groups()
    owner = unique(
        (ref[1] for line in statements
         if (ref := re.fullmatch(rf"{receiver} = &\((_\d+)\.0: output::publication::Staged<.*>\);", line))),
        (reservation.name, "borrow of the built output path"),
    )
    assert re.search(RETURN, projection.string)[1] == build, projection.string
    accessor = Body(mir, r"^publication::<impl at .*>::path\(_1: &Staged<P>\) -> &P$")
    assert accessor.blocks["bb0"][1] == ["_0 = &((*_1).0: P);", "return;"]
    assert arguments == (borrow,), call
    assert f"debug reserved => {owner};" in reservation.body, reservation.name
    # The reached builder owns the original builder argument and borrows
    # the staged field from the successful reservation.
    reserve = reservation.blocks[reserve_block][1][-1]
    supplied = re.match(r"(_\d+) = ", reserve)[1]
    assert any(re.fullmatch(rf"{owner} = move \(\({supplied} as Ok\)\.0: .*Reserved<.*>\);", line)
               for line in statements), (reservation.name, owner, supplied)
    builder = builder_call[2]
    assert f"{builder} = move _5;" in statements, (reservation.name, call)
    assert "debug editor => _6;" in reservation.body and "debug close => _7;" in reservation.body
    drops = (*reservation_drops(owner), "_7", "_6")
    reservation.check_unwind(
        build, abort, drops, before=("reservation::reserve::<A>(",),
        forbidden=(RUN, "publish::<", ">>::call_once(", *(f"drop({place})" for place in drops)),
    )
    result = re.match(r"(_\d+) = ", call)[1]
    _, (*result_flags, discriminant, branch) = reservation.blocks[re.search(RETURN, call)[1]]
    assert all(re.fullmatch(r"_\d+ = const false;", line) for line in result_flags), result_flags
    tag = re.fullmatch(rf"(_\d+) = discriminant\({result}\);", discriminant)[1]
    failed = re.fullmatch(rf"switchInt\((?:copy|move) {tag}\) -> \[0: bb\d+, 1: (bb\d+), .*\];", branch)[1]
    resume, reply = reservation.retirement(failed, owner, DIRECTORY_CLOSE)
    reservation.staging_report(resume, reply)
    editor_drop = "drop(_6)"
    failures = list(reservation.at(failed, forbidden=(editor_drop,)))
    assert failures, (reservation.name, "unreachable builder failure")
    for flags in failures:
        assert list(reservation.at(
            returned, before=(editor_drop,), forbidden=(RUN, "publish::<"),
            entry=(resume, flags),
        )), (reservation.name, "builder failure does not return after dropping the editor")

    run, statements, launch, command = run_output(reservation, "_3")
    assert any(re.fullmatch(rf"{command} = move \(\({result} as Ok\)\.0: Cmd\);", line)
               for line in statements), launch.string
    report = launch[1]
    check, allowed, refused = output_admission(reservation, report)
    assert check == re.search(RETURN, launch.string)[1]
    reservation.check_unwind(run, abort, drops)
    assert allowed == reservation.call(r"Reserved::<.*>::publish::<")
    _, (*moves, _) = reservation.blocks[refused]
    staged, editor = (
        unique((m[1] for line in moves if (m := re.fullmatch(rf"(_\d+) = move {origin};", line))),
               (reservation.name, origin))
        for origin in (rf"\({owner}\.0: output::publication::Staged<.*>\)", "_6")
    )
    resume, reply = reservation.retirement(refused, owner, DIRECTORY_CLOSE)
    reservation.check_unwind(refused, abort, (editor, staged, report), before=(RUN,))
    reservation.check_unwind(resume, abort, (reply, staged, report), before=(RUN,))
    for ty, held in (("Editor", editor), ("Staged<.*>", staged)):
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
        (r"^output::publish::\{closure#0\}\(", r"\bFnOnce<.*>>::call_once\(", ()),
        (r"^direct::edit\(", r"\bOutput<P, H, C, E>>::update\(", ("file",)),
        (PUBLICATION, r"\bPublication<P, H, C, E>>::edit\(", ("file",)),
        (r"::edit\(_1: GeneratedFile,", r"\bTracked::<PathBuf>::edit::<File,", ()),
        (r"::edit\(_1: Tracked<P>,", r"\bdirect::edit::<P, H, C,", ("(_1.0: P)",)),
        (r"::rewrite_text\(_1: GeneratedFile,", r"\bGeneratedFile::edit::<", ()),
        (r"::rewrite_text::\{closure#0\}\(", r"::rewrite::<", ()),
        (r"::rewrite\(_1: &mut Storage", r"= file::<C>\(copy _\d+, (?:copy|move) _2\)", ()),
        (r"::rewrite\(_1: &mut Storage", r"= rewrite::borrowed::<C>\(copy _\d+, (?:copy|move) _2\)", ()),
        (r"^rewrite::borrowed\(", r"\brewrite::call::<", ()),
        (r"^rewrite::call\(_1: C, _2: &\[u8\]", r"\bFnOnce<.*>>::call_once\(", ()),
        (r"::update\(_1: &mut DirectOutput,", r"^_0 = edit_checked::<C>\(copy _2, copy _3, (?:copy|move) _4\)", ()),
        (r"::edit\(_1: &mut Filesystem, _2: &File", r"edit_checked::<Editor>\(copy _2, copy _3, (?:copy|move) _4\)", ()),
        (r"::edit_file\(_1: F,", r"= one::<&mut Storage<'_, F>, R, C>\(", ("_5",)),
        (r"^one\(_1: impl FnOnce\(A\) -> R,", r"\bFnOnce<.*>>::call_once\(", ()),
        (r"::publish\(_1: PendingOutput,", r"\bReserved::<PathBuf, TempDir>::publish::<", ("pending",)),
        (r"^reservation::produce\(", r"\bReserved::<<A as Reservation>::Path, .*>::publish::<", ("reserved",)),
        (r"::publish\(_1: &Reserved<P, D>,", r"= publication::publish::<P, H, C,", ()),
        (r"^output::publish\(", r"\breservation::produce::<Filesystem, Filesystem, .*File, .*\}>\(", ()),
        (r"^direct::produce\(", r"\bedit_produced::<P, H, C,", ()),
        (r"^edit_produced\(", r"\bdirect::edit::<P, H, C,", ()),
        (r"^edit_output\(", r"\bdirect::produce::<.*>\(copy _\d+, run_command,", ("path",)),
    ):
        boundary(mir, abort, signature, call, drops, file=drops == ("file",))
    admission_dispatch(mir, abort)
    publication_retirement(mir, abort)
    elf_plan_admission(mir)
    direct_producer_admission(mir, abort)
    direct_file_retirement(mir)
    print(f"{path.name}: exec handoff, child dispatch, parent signal unwind, terminal retirement, reservation, builder, editor, direct file and publication cleanup laws hold")


def admission_dispatch(mir, abort):
    body = Body(mir, r"^edit_checked\(_1: &File, _2: u64, _3: C\)")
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
    body = Body(mir, r"^file\(_1: &mut FileStorage<&File>,")
    sample, statements, snapshot = body.site(
        r"read_owned\(",
        r"(?P<result>_\d+) = read_owned\((?:move|copy) (_\d+), const 0_u64, (?:move|copy) (_\d+)\)",
    )
    assert f"{snapshot[2]} = no_retag copy ((*_1).0: &std::fs::File);" in statements, (body.name, "wrong snapshot file")
    assert f"{snapshot[3]} = copy ((*_1).1: u64);" in statements, (body.name, "wrong snapshot length")
    for call in ("check_mode", "resize", "write_range"):
        _, _, target = body.site(rf"= {call}\(", rf"= {call}\({PLACE}")
        source = unique(re.findall(rf"^ +{target[1]} = (.*);$", body.body, re.M), call)
        assert source == "no_retag copy ((*_1).0: &std::fs::File)", (body.name, call, "wrong descriptor")
    assert list(body.at(sample, before=("check_mode(",))), (body.name, "snapshot before mode")
    invoke, _, callback = body.site(r"\brewrite::call::<", rf"rewrite::call::<.*>\({PLACE}, {PLACE}\)")
    buffer = unique(re.findall(rf"(_\d+) = move \(\({snapshot['result']} as Ok\)\.0: std::vec::Vec<u8>\);", body.body), body.name)
    owner = unique(re.findall(rf"(_\d+) = move {buffer};", body.body), body.name)
    address = unique(re.findall(rf"(_\d+) = &{owner};", body.body), body.name)
    assert f"{callback[2]} = <Vec<u8> as Deref>::deref(copy {address})" in body.body
    assert ">::call_once(" not in body.body
    body.check_unwind(invoke, abort, (owner,), before=("= read_owned(",), forbidden=("= resize(", "= write_range("))
    retire, statements, call = body.site(r"std::mem::drop::<C>\(", rf"std::mem::drop::<C>\({PLACE}\)")
    assert call[1] == "_2" or f"{call[1]} = move _2;" in statements, (body.name, "wrong unused editor")
    error = unique((m[1] for line in statements if
                    (m := re.match(r"(_\d+) = move \(\(_\d+ as Err\)\.0:", line))), body.name)
    body.check_unwind(retire, abort, (error,))
    body.check_unwind(body.call(r"check_mode\("), abort, ("_2",))
    body.check_unwind(sample, abort, ("_2",))
    for operation in (r"check_mode\(", r"read_owned\("):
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
                         ("elf::prepare(", "sections::edit::<")):
        _, _, reply = edit.site(re.escape(gate), r"^(_\d+) = ")
        requested = edit.call(re.escape(effect))
        assert list(edit.at(requested, before=(gate,))), (edit.name, effect)
        returned = re.search(RETURN, reply.string)[1]
        assert not list(edit.at(requested, entry=(returned, {reply[1]: 1}))), (edit.name, gate)

    # Carry the output borrow through inspection, then pass the caller's
    # name and the admitted table to the image-independent selector.
    start = "table_driver::admit::<"
    _, lines, call = edit.site(re.escape(start), r"^(_\d+) = .+>\(move (_\d+), move (_\d+),")
    assert f"{call[2]} = &(*_1);" in lines and forwarded(lines, call[3], "_3")
    _, _, plan = edit.site(r"elf::prepare\(", rf"^(_\d+) = elf::prepare\(copy _2, copy {call[1]}\)")
    _, _, branch = edit.site(rf"as Try>::branch\((?:move|copy) {plan[1]}\)", r"^(_\d+) = ")
    _, lines, apply = edit.site(r"sections::edit::<", rf"^(_\d+) = .+>\(copy _1, copy (_\d+), {PLACE}\)")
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


def direct_file_retirement(mir):
    # The open reply owns the handle until a branch extracts it. Track the
    # actual handle and original editor through their consuming operations.
    body = Body(mir, r"^direct::edit\(")
    assert "debug editor => _4;" in body.body
    _, _, opening = body.site(r"^_\d+ = .*::open\(copy _1, copy _2\)", r"^(_\d+) = ")
    pair = "(H, file_identity::Entry)"
    source = f"((({opening[1]} as Ok).0: {pair}).0: H)"
    pending = [("bb0", {}, None, None, False, None)]
    reached = set()
    visited = set()
    while pending:
        block, flags, live, opened, result, editor = pending.pop()
        state = block, tuple(sorted(flags.items())), live, opened, result, editor
        if state in visited:
            continue
        visited.add(state)
        cleanup, (*statements, exit) = body.blocks[block]
        assert not cleanup
        flags = body.after(statements, flags)
        for line in statements:
            if transfer := re.fullmatch(r"(_\d+) = (move|copy) (.+);", line):
                target, how, operand = transfer.groups()
                if live == f"({operand}.0: H)":
                    assert how == "move", ("duplicate open tuple move", block, live)
                    live = f"({target}.0: H)"
                elif operand == live:
                    assert how == "move" or operand.endswith(".0: H)"), ("split live file", block, line)
                    live = target
            elif tuple_move := re.fullmatch(r"(_\d+) = \(" + PLACE + r", .+\);", line):
                if live == tuple_move[2]:
                    live = f"({tuple_move[1]}.0: H)"
            elif reply := re.fullmatch(r"(_\d+) = Result::<.*>::Ok\(" + PLACE + r"\);", line):
                if live == f"({reply[2]}.0: H)":
                    live = f"((({reply[1]} as Ok).0: {pair}).0: H)"
        if exit == opening.string:
            assert opened is None and live is None and editor is None, (block, exit)
            next_block = re.search(RETURN, exit)[1]
            pending.extend((next_block, {**flags, opening[1]: reply}, None if reply else source,
                            reply == 0, result, editor) for reply in (0, 1))
            continue
        if "::update(" in exit or "::unlink(" in exit:
            assert live, ("borrow after release", block, exit)
            borrow = unique((line.split()[0] for line in statements if line.endswith(f" = &{live};")), exit)
            assert re.search(rf"(?:copy|move) {borrow}[,)]", exit), (block, exit)
            if "::update(" in exit:
                assert editor is None and f"debug file => {live};" in body.body, (block, live)
                operand = re.search(r", " + PLACE + r"\) ->", exit)[1]
                assert operand == "_4" or f"{operand} = move _4;" in statements, (block, exit)
                editor = "update"
                reached.add("update")
            else:
                assert editor == "update", ("unlink before update", block)
                reached.add("unlink")
        elif "::lookup(" in exit:
            assert block == "bb0" or (live and editor == "update"), ("lookup outside editor cleanup", block)
        elif operation := re.search(r"::(close|abandon)\(copy _1, " + PLACE + r"\)", exit):
            assert live == operation[2], ("retired wrong file", block, live, exit)
            if operation[1] == "close":
                assert editor == "update", ("close before update", block)
                reached.add("close")
            else:
                reached.add("abandon after update" if editor == "update" else "abandon before update")
            live = None
        elif discard := re.search(r"::discard_unused\(copy _1, " + PLACE + r"\)", exit):
            assert not live and editor is None, ("discard before file retirement or after editor consumption", block, exit)
            assert discard[1] == "_4" or f"{discard[1]} = move _4;" in statements, (block, exit)
            reached.add({None: "discard without open", False: "discard after failed open", True: "discard after abandon"}[opened])
            editor = "discard"
        result |= any(line.startswith("_0 = ") for line in (*statements, exit))
        assert not re.match(DROP, exit), ("unrecorded direct file or editor drop", block, exit)
        if exit == "return;":
            assert result and not live and editor, ("unretired direct file or editor", block, live)
        if re.fullmatch(LOCAL, exit):
            flags = body.after((exit,), flags)
        pending.extend((child, flags, live, opened, result, editor) for child in successors(exit, flags))
    assert reached == {"update", "unlink", "close", "abandon before update", "abandon after update",
                       "discard without open", "discard after failed open", "discard after abandon"}, reached
    discard = Body(mir, r"::discard_unused\(_1: &mut DirectOutput, _2: C\)")
    entry, _, drop = discard.site(r"std::mem::drop::<C>", r"std::mem::drop::<C>\((?:copy|move) _2\)")
    assert entry == "bb0" and discard.blocks[re.search(RETURN, drop.string)[1]] == (False, ["return;"])


def direct_producer_admission(mir, abort):
    produce = Body(mir, r"^direct::produce\(")
    assert "debug editor => _5;" in produce.body and "debug command => _3;" in produce.body
    editor = "drop(_5)"
    command_drop = "drop(_3)"
    preflight = ("::lookup(", " = direct::observe::")
    for call in preflight:
        produce.check_unwind(produce.call(re.escape(call)), abort, ("_5", "_3"))

    run, statements, launch, argument = run_output(produce, "_2")
    assert f"{argument} = move _3;" in statements
    produce.check_unwind(run, abort, ("_5",), before=preflight, forbidden=("::from_residual(", editor, command_drop))
    _, (*moves, call) = produce.blocks[re.search(RETURN, launch.string)[1]]
    capture = re.search(rf"= edit_produced::<.*>\(.*(?:copy|move) {launch[1]}, {PLACE}\) ->", call)[1]
    assert capture == "_5" or f"{capture} = move _5;" in moves, call

    admitted = Body(mir, r"^edit_produced\(")
    report = "_4"
    check, allowed, refused = output_admission(admitted, report)
    assert check == "bb0" and allowed == admitted.call(r"direct::edit::<")
    discard, moves, drop = admitted.site(r"::discard_unused\(", rf"::discard_unused\(copy _1, {PLACE}\) ->")
    assert refused == discard and (drop[1] == "_5" or f"{drop[1]} = move _5;" in moves)
    admitted.check_unwind(discard, abort, (report,), forbidden=("direct::edit::<",))
    report_block = re.search(RETURN, drop.string)[1]
    _, moves = admitted.blocks[report_block]
    formed = unique((line for line in moves if "::ProducerReturned(" in line), admitted.name)
    operand = re.search(rf"::ProducerReturned\({PLACE}\);", formed)[1]
    assert operand == report or f"{operand} = move {report};" in moves

    rejected = produce.call(r"::from_residual\(")
    returned = produce.call(r"^return;")
    command = produce.call(re.escape(command_drop))
    forbidden = (RUN, "edit_produced::<")
    failures = list(produce.at(rejected, before=preflight,
                               forbidden=(*forbidden, editor, command_drop)))
    assert failures, (produce.name, "unreachable preflight rejection")
    for flags in failures:
        exit = produce.blocks[rejected][1][-1]
        entry = (re.search(RETURN, exit)[1], flags)
        assert list(produce.at(command, before=(editor,), forbidden=forbidden, entry=entry))
        assert list(produce.at(returned, before=(editor, command_drop), forbidden=forbidden, entry=entry))


if __name__ == "__main__":
    unwind, abort = map(Path, sys.argv[1:])
    check(unwind, False)
    check(abort, True)
