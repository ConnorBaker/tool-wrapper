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
        actual = re.fullmatch(rf"(_\d+) = {operation}\((?:copy _4, )?move {temp}\) -> .*", call)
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


def supervised_parent(mir, abort):
    # The restoration proof abstracts the guard as a mutable Option. Bind it
    # to the owned native temporary and its actual compiler cleanup edge.
    scope = Body(mir, r"^process::linux::supervise\(_1: &mut Command,")
    launch, _, invocation = scope.site(r"launch::run::<LinuxLaunch>\(", r"\(copy (_\d+), copy _1, copy _2,")
    ref = invocation[1]
    saved, initialized, borrowed, *_ = scope.blocks["bb0"][1]
    initial = re.fullmatch(r"(_\d+) = Option::<ChildSetup<sigset_t, sigaction>>::None;", saved)
    assert initial, (scope.name, saved)
    guard = re.fullmatch(rf"(_\d+) = LinuxLaunch {{ saved: move {initial[1]} }};", initialized)
    assert guard, (scope.name, initialized)
    scope.check_unwind(launch, abort, (guard[1],))
    assert borrowed == f"{ref} = &mut {guard[1]};", (scope.name, borrowed)
    for local, assignment in ((guard[1], initialized), (ref, borrowed)):
        writes = [line for _, lines in scope.blocks.values() for line in lines
                  if line.startswith(f"{local} = ")]
        assert writes == [assignment], (scope.name, writes)
    retired = scope.call(rf"^drop\({guard[1]}\)")
    assert re.search(RETURN, invocation.string)[1] == retired, (scope.name, invocation.string)

    # Both callers transfer the original command to the same owner. An
    # escaping panic during supervision crosses the guard before the command.
    for signature, command in (
        (r"::run_command\(_1: Command,", "_1"),
        (r"::supervise\(_1: &mut &.*\bTool(?:<.*>)?, _2: Command,", "_2"),
    ):
        caller = Body(mir, signature)
        handoff, _, operand = caller.site(r"::run_command_report\(", r"::run_command_report\(" + PLACE + ",")
        assert operand[1] == command or f"{operand[1]} = move {command};" in caller.blocks["bb0"][1]
        caller.check_unwind(handoff, abort, ())

    owner = Body(mir, r"::run_command_report\(_1: Command,")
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
        return Body(mir, rf"::run_command_report::\{{closure#\d+\}}\(_1: {re.escape(closure)}, _2: \(\), _3: {input}")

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

    preparation = Body(mir, r"^launch::run\(_1: &mut P,")
    block_signal = "block::<<P as Parent>::Signals>("
    block_call = re.escape(block_signal)
    block, _, observed = preparation.site(block_call, rf"^(_\d+) = {block_call}copy _4, copy _6\) ->")
    bridge, lines, setup = preparation.site(
        r"run_blocked::<P>\(", r"^_0 = run_blocked::<P>\(copy _1, copy _2, copy _3, copy _4, copy (_\d+), copy _6\) ->"
    )
    saved = unique((line for line in lines if f"({observed[1]} as Ok)" in line), observed.string)
    values = re.match(r"(_\d+) = ", saved)[1]
    fields = re.fullmatch(
        rf"{setup[1]} = ChildSetup::.* \{{ parent: copy _5, mask: copy (_\d+), action: copy (_\d+) \}};", lines[-1]
    )
    for index, local in enumerate(fields.groups()):
        assert any(line.startswith(f"{local} = copy ({values}.{index}:") for line in lines), lines
    preparation.check_unwind(block, abort, ())
    preparation.check_unwind(bridge, abort, (), before=(block_signal,))

    driver = Body(mir, r"^run_blocked\(_1: &mut P,")
    protect = "<P as Parent>::protect(copy _1,"
    driver.call(re.escape(protect))
    child = unique(re.findall(r"debug child => (_\d+);", driver.body), "supervised child owner")
    account, _, operands = driver.site(r"\baccount::<", r"\(copy (_\d+), move _\d+,")
    group = driver.call(r"process::group::Group::shared\(")
    assert f"{operands[1]} = &mut {child};" in driver.blocks[group][1], operands.string
    release = "<P as Parent>::release("
    for block in (group, account):
        driver.check_unwind(block, abort, (child,), before=(protect,), forbidden=(release,))

    # An escaping panic during explicit restoration leaves the guard armed.
    restore = driver.call(r"ChildSetup::<.*>::restore::<<P as Parent>::Signals>\(")
    outcome = unique(re.findall(r"debug outcome => (_\d+);", driver.body), "primary outcome owner")
    driver.check_unwind(restore, abort, (outcome,), before=(protect,), forbidden=(release,))


def boundary(mir, abort, signature, call, drops=(), *, file=False):
    body = Body(mir, signature)
    target = body.call(call)
    _, (*statements, exit) = body.blocks[target]
    if signature.startswith((r"^file\(", r"^rewrite::borrowed\(", r"::rewrite\(_1: &mut Artifact")):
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
    elif drops == ("reserved",):
        owner = unique(
            (
                name
                for name in re.findall(r"debug reserved => (_\d+);", body.body)
                if any(re.search(rf" = &(?:\({name}\.|{name};)", line) for line in statements)
            ),
            (body.name, "publication reservation"),
        )
        resume, reply = body.retirement(re.search(RETURN, exit)[1], re.escape(owner), r"<G as Retire<.*>>::retire")
        body.staging_report(resume, reply)
        drops = reservation_drops(owner)
    elif drops == ("pending",):
        owner = "(_1.0: output::reservation::Reserved<std::path::PathBuf, tempfile::TempDir>)"
        resume, reply = body.retirement(re.search(RETURN, exit)[1], re.escape(owner), "close_stage")
        body.staging_report(resume, reply)
        drops = (
            f"({owner}.0: output::publication::Staged<std::path::PathBuf>)",
            f"({owner}.2: tempfile::TempDir)",
        )

    before = (">::snapshot(",) if signature.startswith(r"^file\(") else ()
    forbidden = (">::resize(", ">::write(") if before else ()
    body.check_unwind(target, abort, drops, before=before, forbidden=forbidden)


PUBLICATION = r"^publish\(_1: &mut I"


def publication_retirement(mir, abort):
    native = Body(mir, r"::retire\(_1: &mut Filesystem, _2: std::fs::File\)")
    native.returning(r"_\d+ = (?:files::open::)?retire_file\((?:copy|move) _2\)", abort=abort)
    close = Body(mir, r"^(?:files::open::)?retire_file\(_1: std::fs::File\)")
    close.returning(r"_\d+ = (?:files::open::)?drop_file\((?:copy|move) _1\)", abort=abort)
    drop = Body(mir, r"^(?:files::open::)?drop_file\(_1: std::fs::File\)")
    drop.returning(r"_\d+ = std::mem::drop::<std::fs::File>\((?:copy|move) _1\)", abort=abort)

    publication = Body(mir, PUBLICATION)
    assert "debug editor => _4;" in publication.body, publication.name
    unused = publication.call(r"^drop\(_4\)")
    stat, edit, retire = (f"<I as Publication<P, H, C, E>>::{operation}("
                          for operation in ("stat", "edit", "retire"))

    # The Rust proof orders the explicit descriptor retirements. Bind it to
    # compiler cleanup of an editor that was never transferred to edit.
    inspected = set()
    for _, observed in publication.paths(unused, (stat, edit, retire)):
        assert edit not in observed, (publication.name, "transferred editor dropped again")
        if stat in observed:
            assert retire in observed, (publication.name, "unused editor dropped before staged file")
        inspected.add(stat in observed)
    assert inspected == {False, True}, (publication.name, "missing unused-editor branch")


def reservation_failure(body, reserve, returned, abort):
    # Reserve takes the original path before any use of these owned arguments.
    owners = ("_8", "_7", "_6")
    assert all(f"debug {name} => {owner};" in body.body
               for name, owner in zip(("editor", "scratch", "build"), owners))
    assert reserve == "bb0", (body.name, reserve)
    _, (*initial, call) = body.blocks[reserve]
    drop_flag = r"_\d+ = const (?:true|false);"
    assert all(re.fullmatch(drop_flag, line) for line in initial), (body.name, initial)
    supplied = re.fullmatch(r"(_\d+) = reservation::reserve::<A>\(copy _1, copy _5\) -> .*", call)[1]
    flags = body.after(initial, {})
    body.check_unwind_edge(call, flags, abort, owners)

    _, (discriminant, select) = body.blocks[re.search(RETURN, call)[1]]
    tag = re.fullmatch(rf"(_\d+) = discriminant\({supplied}\);", discriminant)[1]
    failed = re.fullmatch(rf"switchInt\((?:copy|move) {tag}\) -> \[0: bb\d+, 1: (bb\d+), .+\];", select)[1]

    # The verified constructor turns the original reservation error into a
    # NoOwner report before the unused builder, scratch and editor are dropped.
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


def reservation_forwarding(mir):
    public = Body(mir, r"::publish_output\(_1: &.*\bTool(?:<.*>)?,")
    block, statements, delegate = public.site(
        r"output::produce::<",
        r"^_0 = output::produce::<.*>\(copy _1, copy _2, (?:copy|move) _3, (?:copy|move) _4\) ->",
    )
    assert block == "bb0" and not statements, (public.name, statements)
    assert public.blocks[re.search(RETURN, delegate.string)[1]] == (False, ["return;"]), public.name

    output = Body(mir, r"^output::produce\(")
    _, statements, captures = output.site(
        r"reservation::produce::<",
        r"^_0 = reservation::produce::<.*>\((?:copy _\d+, ){5}" + ", ".join([PLACE] * 3) + r"\) ->",
    )
    build, scratch, editor = captures.groups()
    assert any(re.fullmatch(rf"{build} = {{closure@.*}} {{ command: move _3 }};", line) for line in statements), (output.name, build)
    assert f"{scratch} = Option::<ScratchDirectory>::None;" in statements, (output.name, scratch)
    assert editor == "_4" or f"{editor} = move _4;" in statements, (output.name, editor)
    assert output.blocks[re.search(RETURN, captures.string)[1]] == (False, ["return;"]), output.name


def terminal_retirement(mir, abort):
    choice = Body(mir, r"^choose\(_1: &mut T\) -> process::group::Group$")
    owner = unique(re.findall(r"(_\d+) = move \(\(_\d+ as Some\)\.0: <T as .*Terminal>::Handle\);",
                              choice.body), "terminal owner")
    assert f"debug tty => {owner};" in choice.body, choice.name
    group, _, query = choice.site(r"<T as Terminal>::process_group\(",
                                   r"(_\d+) = <T as Terminal>::process_group\(copy _1\) ->")
    observe, borrows, sample = choice.site(r"<T as Terminal>::foreground_group\(",
                                          r"::foreground_group\(copy _1, " + PLACE + r"\)")
    retire, moves, release_call = choice.site(r"<T as Terminal>::release_tty\(",
                                              r"::release_tty\(copy _1, " + PLACE + r"\)")
    assert f"{sample[1]} = &{owner};" in borrows, sample.string
    assert release_call[1] == owner or f"{release_call[1]} = move {owner};" in moves, release_call.string
    choice.check_unwind(group, abort, (owner,))
    choice.check_unwind(observe, abort, (owner,), before=("::process_group(",),
                        forbidden=("::release_tty(",))
    choice.check_unwind(retire, abort, (), before=("::process_group(",))

    _, (compare, branch) = choice.blocks[re.search(RETURN, query.string)[1]]
    visible = re.fullmatch(rf"(_\d+) = Gt\(copy {query[1]}, const 0_i32\);", compare)[1]
    nonpositive = re.fullmatch(rf"switchInt\(copy {visible}\) -> \[0: (bb\d+), otherwise: {observe}\];", branch)[1]
    assert list(choice.at(retire, forbidden=("::foreground_group(",), entry=(nonpositive, {})))
    assert list(choice.at(retire, entry=(re.search(RETURN, sample.string)[1], {})))
    _, (decision,) = choice.blocks[re.search(RETURN, release_call.string)[1]]
    child_led = re.fullmatch(rf"switchInt\(copy {visible}\) -> \[0: (bb\d+), otherwise: bb\d+\];", decision)[1]
    assert choice.blocks[child_led][1][0] == "_0 = process::group::Group::ChildLed;"
    streams = choice.call(r"probe_standard::<T>\(")
    choice.check_unwind(streams, abort, (), before=("::release_tty(",), forbidden=(f"drop({owner})",))

    release = Body(mir, r"::release_tty\(_1: &mut LinuxLaunch, _2: std::fs::File\)")
    release.call(r"std::mem::drop::<std::fs::File>\((?:move|copy) _2\)")

    foreground = Body(mir, r"::foreground_group\(_1: &mut LinuxLaunch, _2: &std::fs::File\)")
    query = r"rustix::termios::tcgetpgrp::<&std::fs::File>"
    foreground.site(query, query + r"\((?:move|copy) _2\)")
    option = foreground.call(r"Result::<rustix::process::Pid, Errno>::ok\(")
    assert list(foreground.at(option, (query,)))


def staged_rewrite(mir, abort):
    # A failed read consumes the unused editor. Once called, it is no longer
    # available for cleanup. The input survives the callback and any store.
    body = Body(mir, r"::stage_rewrite\(_1:")
    original, replacement = (
        unique(re.findall(rf"debug {name} => (_\d+);", body.body), name)
        for name in ("bytes", "replacement")
    )
    read, discard, edit, store = ("read_regular(", "std::mem::drop::<", ">::call_once(", ">::stage(")
    error = unique(re.findall(r"(_\d+) = move \(\(_\d+ as Err\).0: read_budget::ReadError\);", body.body), "read error")
    for target, drops, earlier, excluded in (
        (read, ("_4",), (), (discard, edit, store)),
        (discard, (error,), (read,), (edit, store)),
        (edit, (original,), (read,), (discard, store)),
        (store, (replacement, original), (read, edit), (discard,)),
    ):
        body.check_unwind(body.call(re.escape(target)), abort, drops, before=earlier, forbidden=excluded)


def response_retirement(mir, abort):
    # A borrowed capture drops the actual callback in the outer function,
    # after discard. Both routes transfer the callback to the walker.
    visit = Body(mir, r"^response::visit\(")
    assignment, call = visit.blocks["bb0"][1]
    owner = re.fullmatch(r"(_\d+) = \{closure@.*\} \{ visit: move _4 \};", assignment)
    assert owner and "= response::walk::<" in call and f", move {owner[1]}) ->" in call, visit.name

    rewrite = Body(mir, r"^rewrite\(")
    call, = rewrite.blocks["bb0"][1]
    assert "= response::walk::<" in call and re.search(r", (?:move|copy) _4\) ->", call), rewrite.name

    # Follow the actual normal edges of the partial move and discard.
    take = Body(mir, r"^response::<impl .*>::into_files\(_1: Walker<S, F>\)")
    take.returning(
        r"_0 = move \(_1\.2: staged::Owners<.*>\); drop\(\(_1\.0: S\)\)",
        r"drop\(\(_1\.4: F\)\)",
    )
    take.check_unwind_edge(take.blocks["bb0"][1][-1], {}, abort, ("(_1.4: F)",))
    discard = Body(mir, r"^response::<impl .*>::discard\(_1: Walker<S, F>\)")
    detach = r"<Walker<S, F> as Session<.*>>::into_files\((?:copy|move) _1\)"
    _, preparation, detached = discard.site(detach, rf"^(_\d+) = {detach} ->")
    storage = unique(re.findall(r"(_\d+) = &mut _\d+;", " ".join(preparation)), discard.name)
    discard.returning(
        rf"{storage} = &mut _\d+; {detached[1]} = {detach}",
        rf"_\d+ = retire::<&CStr, LinuxDescriptors>\((?:copy|move) {storage}, move {detached[1]}\)",
        abort=abort,
    )


def check(path, abort):
    mir = re.findall(r"^fn ([^\n]+) \{\n(.*?)^}", path.read_text(), re.M | re.S)
    # A direct FnMut call can hide a receiver change from the verifier.
    # Each invocation consumes one reborrow through FnOnce instead.
    for name, body in mir:
        assert "::call_mut(" not in body, name
    response_retirement(mir, abort)
    staged_rewrite(mir, abort)
    reservation = Body(mir, r"^reservation::produce\(")
    reserve_block = reservation.call(r"= reservation::reserve::<A>\(")
    returned = reservation.call(r"^return;$")
    reservation_failure(reservation, reserve_block, returned, abort)
    reservation_forwarding(mir)
    terminal_retirement(mir, abort)
    supervised_parent(mir, abort)

    build = reservation.call(r"Builder<<A as (?:reservation::)?Reservation>::Path>>::command\(")
    call = reservation.blocks[build][1][-1]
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
    assert re.search(rf", (?:copy|move) {borrow}\) ->", call), call
    assert f"debug reserved => {owner};" in reservation.body, reservation.name
    # The reached builder owns the original builder argument and borrows
    # the staged field from the successful reservation.
    reserve = reservation.blocks[reserve_block][1][-1]
    supplied = re.match(r"(_\d+) = ", reserve)[1]
    assert any(re.fullmatch(rf"{owner} = move \(\({supplied} as Ok\)\.0: .*Reserved<.*>\);", line)
               for line in statements), (reservation.name, owner, supplied)
    builder = re.search(r"::command\(move (_\d+),", call)[1]
    assert f"{builder} = move _6;" in statements, (reservation.name, call)
    assert "debug editor => _8;" in reservation.body and "debug scratch => _7;" in reservation.body
    drops = (*reservation_drops(owner), "_8", "_7")
    reservation.check_unwind(
        build, abort, drops, before=("reservation::reserve::<A>(",),
        forbidden=("gate::<", "publish::<", "::retire(", *(f"drop({place})" for place in drops)),
    )
    result = re.match(r"(_\d+) = ", call)[1]
    _, (*result_flags, discriminant, branch) = reservation.blocks[re.search(RETURN, call)[1]]
    assert all(re.fullmatch(r"_\d+ = const false;", line) for line in result_flags), result_flags
    tag = re.fullmatch(rf"(_\d+) = discriminant\({result}\);", discriminant)[1]
    failed = re.fullmatch(rf"switchInt\((?:copy|move) {tag}\) -> \[0: bb\d+, 1: (bb\d+), .*\];", branch)[1]
    resume, reply = reservation.retirement(failed, owner, r"<G as Retire<.*>>::retire")
    reservation.staging_report(resume, reply)
    editor_drop = "drop(_8)"
    failures = list(reservation.at(failed, forbidden=(editor_drop,)))
    assert failures, (reservation.name, "unreachable builder failure")
    for flags in failures:
        assert list(reservation.at(
            returned, before=(editor_drop,), forbidden=("gate::<", "publish::<"),
            entry=(resume, flags),
        )), (reservation.name, "builder failure does not return after dropping the editor")

    # The retained directory moves into the same callback on both discards.
    _, statements, pair = reservation.site(r"= gate::<R, G, \(Reserved", r", move (_\d+), const false\) ->")
    moved, editor = unique(
        (fields.groups() for line in statements
         if (fields := re.fullmatch(rf"{pair[1]} = \(move (_\d+), move (_\d+)\);", line))),
        (reservation.name, "producer callback fields"),
    )
    assert f"{moved} = move {owner};" in statements, (reservation.name, owner, moved)
    assert f"{editor} = move _8;" in statements, (reservation.name, editor)

    gate = Body(mir, r"^gate\(_1: &mut R, _2: &mut G,")
    assert "debug callback => _5;" in gate.body, gate.name
    _, statements, forwarded = gate.site(r"= finish_gate::<", rf", {PLACE}\) ->")
    assert forwarded[1] == "_5" or f"{forwarded[1]} = move _5;" in statements, forwarded.string

    finish = Body(mir, r"^finish_gate\(_1: &mut G,")
    assert "debug callback => _4;" in finish.body, finish.name
    release_scratch = "Resources<C>>::release_scratch("
    finish.call(re.escape(release_scratch))
    pending = unique(re.findall(r"debug pending => (_\d+);", finish.body), finish.name)
    lines, captured = unique(
        ((lines, matched) for _, lines in finish.blocks.values() for line in lines
         if (matched := re.fullmatch(rf"{pending} = Result::<C, .*>::Ok\({PLACE}\);", line))),
        (finish.name, "pending callback"),
    )
    assert captured[1] == "_4" or f"{captured[1]} = move _4;" in lines, captured.string
    early, late = [], []
    for block, (cleanup, (*statements, call)) in finish.blocks.items():
        if cleanup or "Resources<C>>::discard(" not in call:
            continue
        callback = re.search(r"::discard\((?:copy|move) _1, (?:copy|move) (_\d+)\) ->", call)[1]
        if callback == "_4" or f"{callback} = move _4;" in statements:
            early.append(block)
        else:
            assert f"{callback} = move (({pending} as Ok).0: C);" in statements, (finish.name, call)
            late.append(block)
    assert list(finish.at(unique(early, finish.name), forbidden=(release_scratch,)))
    assert list(finish.at(unique(late, finish.name), before=(release_scratch,)))

    discard = Body(mir, r"^process::.*::discard\(_1: &mut RunCompletion, _2: C\)")
    drop_callback = discard.call(r"std::mem::drop::<C>\((?:copy|move) _2\)")
    assert drop_callback == "bb0", discard.name
    discard = Body(mir, r"^output::.*::discard\(_1: &mut OutputCompletion,")
    stage = unique(re.findall(r"debug reserved => (_\d+);", discard.body), discard.name)
    editor = unique(re.findall(r"debug editor => (_\d+);", discard.body), discard.name)
    assert f"{stage} = move (_2.0: output::reservation::Reserved<std::path::PathBuf, tempfile::TempDir>);" in discard.blocks["bb0"][1]
    assert f"{editor} = move (_2.1: C);" in discard.blocks["bb0"][1]
    resume, reply = discard.retirement("bb0", stage, "close_stage")
    _, (*statements, call) = discard.blocks[resume]
    dropped = re.search(r"std::mem::drop::<C>\((?:copy|move) (_\d+)\)", call)[1]
    assert dropped == editor or f"{dropped} = move {editor};" in statements, (discard.name, call)
    if reply != "_0":
        assert f"_0 = move {reply};" in discard.blocks[re.search(RETURN, call)[1]][1]

    close = Body(mir, r"^close_stage\(_1: TempDir\)")
    assert close.call(r"_0 = TempDir::close\((?:copy|move) _1\)") == "bb0", close.name
    retire = Body(mir, r"^output::.*::retire\(_1: &mut OutputCompletion, _2: TempDir\)")
    assert retire.call(r"_0 = close_stage\((?:copy|move) _2\)") == "bb0", retire.name

    for signature, call, drops in (
        (r"::command\(_1: B, _2: &O\)", r"\bFnOnce<.*>>::call_once\(", ()),
        (r"^output::produce::\{closure#0\}\(", r"\bFnOnce<.*>>::call_once\(", ()),
        (r"^direct::edit\(", r"\bOutput<P, H, C, E>>::update\(", ("file",)),
        (PUBLICATION, r"\bPublication<P, H, C, E>>::edit\(", ("file",)),
        (r"::edit\(_1: GeneratedFile,", r"\bTracked::<PathBuf>::edit::<std::fs::File,", ()),
        (r"::edit\(_1: Tracked<P>,", r"\bdirect::edit::<P, H, C,", ("(_1.0: P)",)),
        (r"::rewrite_text\(_1: GeneratedFile,", r"\bGeneratedFile::edit::<", ()),
        (r"::rewrite_text::\{closure#0\}\(", r"::rewrite::<", ()),
        (r"::rewrite\(_1: &mut storage::Storage", r"::rewrite_storage::<", ()),
        (r"::rewrite_storage\(_1: &mut storage::Storage", r"= file::<F, C>", ()),
        (r"::rewrite_storage\(_1: &mut storage::Storage", r"= rewrite::borrowed::<", ()),
        (r"^file\(_1: &mut F,", r"\brewrite::call::<", ("_10",)),
        (r"^rewrite::borrowed\(", r"\brewrite::call::<", ()),
        (r"^rewrite::call\(_1: C, _2: &\[u8\]", r"\bFnOnce<.*>>::call_once\(", ()),
        (r"::update\(_1: &mut DirectOutput,", r"::edit_checked::<", ()),
        (r"::edit\(_1: &mut Filesystem, _2: &std::fs::File", r"::edit_checked::<", ()),
        (r"::edit_checked\(_1: &std::fs::File", r"= complete_edit::<std::fs::File,", ()),
        (r"^complete_edit\(_1: &mut I,", r"\bEditing<H, C, R>>::invoke\(", ()),
        (r"::invoke\(_1: &mut FileInspection,", r"\bFnOnce<.*>>::call_once\(", ()),
        (r"::discard\(_1: &mut FileInspection,", r"\bstd::mem::drop::<C>\((?:copy|move) _3\)", ()),
        (r"::publish\(_1: PendingOutput,", r"\bReserved::<PathBuf, TempDir>::publish::<", ("pending",)),
        (r"^reservation::produce\(", r"\bReserved::<<A as reservation::Reservation>::Path, .*>::publish::<", ("reserved",)),
        (r"::publish\(_1: &Reserved<P, D>,", r"= publish::<P, H, C,", ()),
        (r"^output::produce\(", r"\breservation::produce::<Filesystem, Filesystem, .*std::fs::File>\(", ()),
        (r"::publish_output\(_1: &.*\bTool(?:<.*>)?,", r"\boutput::produce::<", ()),
        (r"^direct::produce\(", r"\bedit_admitted::<P, H, C,", ()),
        (r"^edit_admitted\(", r"\bdirect::edit::<P, H, C,", ()),
        (r"^edit_after\(", r"\bdirect::produce::<PathBuf, std::fs::File,", ("_3",)),
        (r"::edit_output\(_1: &.*\bTool(?:<.*>)?,", r"\bedit_after::<", ()),
    ):
        boundary(mir, abort, signature, call, drops, file=drops == ("file",))
    admission_dispatch(mir, abort)
    publication_retirement(mir, abort)
    elf_plan_admission(mir)
    direct_producer_admission(mir)
    direct_file_retirement(mir)
    print(f"{path.name}: parent signal unwind, terminal retirement, reservation, builder, editor, direct file and publication cleanup laws hold")


def admission_dispatch(mir, abort):
    body = Body(mir, r"^complete_edit\(_1: &mut I,")
    invoke = body.call(r"Editing<H, C, R>>::invoke\(copy _1, copy _2, copy _\d+, (?:copy|move) _4,")
    discard, statements, call = body.site(
        r"Editing<H, C, R>>::discard\(",
        r"Editing<H, C, R>>::discard\(copy _1, copy _2, (?:copy|move) _4\)",
    )
    error = unique((match[1] for line in statements if (match := re.match(r"(_\d+) = move \(\(_3 as Err\)", line))), call.string)
    assert list(body.at(invoke, entry=("bb0", {"_3": 0}))), body.name
    assert not list(body.at(invoke, entry=("bb0", {"_3": 1}))), body.name
    assert not list(body.at(discard, entry=("bb0", {"_3": 0}))), body.name
    body.check_unwind(discard, abort, (error, "_5"))


def elf_plan_admission(mir):
    edit = Body(mir, r"^edit_elf_sections_with_versions\(")
    for gate, effect in (("::check_edit_mode(", "object_elf::tables("),
                         ("elf::prepare::<", "sections::edit::<")):
        _, _, reply = edit.site(re.escape(gate), r"^(_\d+) = ")
        requested = edit.call(re.escape(effect))
        assert list(edit.at(requested, before=(gate,))), (edit.name, effect)
        returned = re.search(RETURN, reply.string)[1]
        assert not list(edit.at(requested, entry=(returned, {reply[1]: 1}))), (edit.name, gate)


def direct_file_retirement(mir):
    # The open reply owns the handle until a branch extracts it. Track the
    # actual handle through update and cleanup borrows and consuming calls.
    body = Body(mir, r"^direct::edit\(")
    _, _, call = body.site(r"^_\d+ = .*::open\(copy _1, copy _2\)", r"^(_\d+) = ")
    opening = call[1]
    opened = f"(({opening} as Ok).0: (H, file_identity::Entry))"
    source = f"({opened}.0: H)"
    start = re.search(RETURN, call.string)[1]
    pending = [(start, {opening: reply}, None if reply else source, False, False) for reply in (0, 1)]
    reached = set()
    visited = set()
    while pending:
        block, flags, live, result, updated = pending.pop()
        state = block, tuple(sorted(flags.items())), live, result, updated
        if state in visited:
            continue
        visited.add(state)
        cleanup, (*statements, exit) = body.blocks[block]
        assert not cleanup
        flags = body.after(statements, flags)
        for line in statements:
            if transfer := re.fullmatch(r"(_\d+) = (move|copy) (.+);", line):
                target, how, operand = transfer.groups()
                if operand == opened:
                    assert how == "move" and live == source, ("duplicate open tuple move", block, live)
                    live = f"({target}.0: H)"
                elif operand == source or re.fullmatch(r"\(_\d+\.0: H\)", operand):
                    # Rustc can spell the extraction of a moved tuple field as copy.
                    assert live == operand, ("wrong file extraction", block, live, line)
                    live = target
                elif operand == live:
                    assert how == "move", ("split live file", block, line)
                    live = target
        if "::update(" in exit or "::unlink(" in exit:
            assert live, ("borrow after release", block, exit)
            borrow = unique((line.split()[0] for line in statements if line.endswith(f" = &{live};")), exit)
            assert re.search(rf"(?:copy|move) {borrow}[,)]", exit), (block, exit)
            if "::update(" in exit:
                assert not updated and f"debug file => {live};" in body.body, (block, live)
                updated = True
                reached.add("update")
            else:
                assert updated, ("unlink before update", block)
                reached.add("unlink")
        elif "::lookup(" in exit:
            assert live and updated, ("lookup outside editor cleanup", block)
        elif operation := re.search(r"::(close|abandon)\(copy _1, " + PLACE + r"\)", exit):
            assert live == operation[2], ("retired wrong file", block, live, exit)
            if operation[1] == "close":
                assert updated, ("close before update", block)
                reached.add("close")
            else:
                reached.add("abandon after update" if updated else "abandon before update")
            live = None
        result |= any(line.startswith("_0 = ") for line in (*statements, exit))
        if drop := re.match(DROP, exit):
            if drop[1] == "_4":
                assert not live, ("editor dropped before file", block)
            else:
                assert not live, ("unexpected direct file drop", block, live, exit)
        if exit == "return;":
            assert result and not live, ("unretired direct file", block, live)
        if re.fullmatch(LOCAL, exit):
            flags = body.after((exit,), flags)
        pending.extend((child, flags, live, result, updated) for child in successors(exit, flags))
    assert reached == {"update", "unlink", "close", "abandon before update", "abandon after update"}, reached


def direct_producer_admission(mir):
    produce = Body(mir, r"^direct::produce\(")
    assert "debug editor => _6;" in produce.body and "debug launch => _4;" in produce.body
    edit = "drop(_6)"
    launch = "drop(_4)"
    preflight = ("::lookup(", " = direct::observe::")

    # The successful preflight moves its original launch and editor into the
    # shared gate, leaving launch diagnostics to the caller.
    gate, statements, owners = produce.site(
        r"= gate::<R, G, C>\(",
        r"\(copy _2, copy _3, move (_\d+), move (_\d+), move (_\d+), const false\) ->",
    )
    assigned = dict(re.fullmatch(LOCAL, line).groups() for line in statements)
    assert tuple(assigned.get(owner) for owner in owners.groups()) == (
        "move (_4.0: <R as process::producer::Runner>::Command)",
        "move (_4.1: <R as process::producer::Runner>::Scratch)",
        "move _6",
    ), (produce.name, owners.string)
    assert list(produce.at(gate, before=preflight, forbidden=("::from_residual(", edit, launch)))

    rejected = produce.call(r"::from_residual\(")
    returned = produce.call(r"^return;")
    command = produce.call(r"^drop\(_4\)")
    forbidden = ("gate::<", "edit_admitted::<")
    failures = list(produce.at(rejected, before=preflight,
                               forbidden=(*forbidden, edit, launch)))
    assert failures, (produce.name, "unreachable preflight rejection")
    for flags in failures:
        exit = produce.blocks[rejected][1][-1]
        entry = (re.search(RETURN, exit)[1], flags)
        assert list(produce.at(command, before=(edit,), forbidden=forbidden, entry=entry))
        assert list(produce.at(returned, before=(edit, launch), forbidden=forbidden, entry=entry))


if __name__ == "__main__":
    unwind, abort = map(Path, sys.argv[1:])
    check(unwind, False)
    check(abort, True)
