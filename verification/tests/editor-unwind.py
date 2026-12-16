"""Check resource lifetimes in pinned rustc MIR after drop elaboration."""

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

    def at(self, target, before=(), forbidden=(), *, entry=None):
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
             if (match := re.fullmatch(rf"(_\d+) = move \(({owner})\.3: .*\);", line))),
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
        f"({owner}.0: <A as output::reservation::Reservation>::Path)",
        f"({owner}.1: <A as output::reservation::Reservation>::Path)",
        f"({owner}.3: <A as output::reservation::Reservation>::Directory)",
    )


def supervised_parent(mir, abort):
    # The restoration proof abstracts the guard as a mutable Option. Bind it
    # to the owned native temporary and its actual compiler cleanup edge.
    scope = Body(mir, r"^process::linux::supervise\(_1: &mut Command,")
    launch = scope.call(r"launch::run::<LinuxLaunch>\(")
    call = scope.blocks[launch][1][-1]
    ref = re.search(r"\(copy (_\d+), copy _1, copy _2,", call)[1]
    saved, initialized, borrowed, *_ = scope.blocks["bb0"][1]
    initial = re.fullmatch(r"(_\d+) = Option::<ChildSetup<sigset_t, sigaction>>::None;", saved)
    assert initial, (scope.name, saved)
    guard = re.fullmatch(rf"(_\d+) = LinuxLaunch {{ saved: move {initial[1]} }};", initialized)
    assert guard, (scope.name, initialized)
    scope.check_unwind(launch, abort, (guard[1],))
    assert borrowed == f"{ref} = &mut {guard[1]};", (scope.name, borrowed, call)
    for local, assignment in ((guard[1], initialized), (ref, borrowed)):
        writes = [line for _, lines in scope.blocks.values() for line in lines
                  if line.startswith(f"{local} = ")]
        assert writes == [assignment], (scope.name, writes)
    retired = scope.call(rf"^drop\({guard[1]}\)")
    assert re.search(RETURN, call)[1] == retired, (scope.name, call)

    # Both callers transfer the original command to the same owner. An
    # escaping panic during supervision crosses the guard before the command.
    for signature, command in (
        (r"::run_command\(_1: Command,", "_1"),
        (r"::supervise\(_1: &mut &.*\bTool(?:<.*>)?, _2: Command,", "_2"),
    ):
        caller = Body(mir, signature)
        handoff = caller.call(r"::run_command_report\(")
        argument = re.search(r"::run_command_report\((?:copy|move) (_\d+),", caller.blocks[handoff][1][-1])[1]
        assert argument == command or f"{argument} = move {command};" in caller.blocks["bb0"][1]
        caller.check_unwind(handoff, abort, ())

    owner = Body(mir, r"::run_command_report\(_1: Command,")
    supervise_call = "process::linux::supervise("
    diagnostic_call = "launch_failed("
    program_call = "Command::get_program("
    release_call = "std::mem::drop::<Command>("
    supervise = owner.call(re.escape(supervise_call))
    call = owner.blocks[supervise][1][-1]
    report, ref = re.search(rf"(_\d+) = {re.escape(supervise_call)}copy (_\d+),", call).groups()
    assert f"{ref} = &mut _1;" in owner.blocks[supervise][1], (owner.name, call)
    owner.check_unwind(supervise, abort, ("_1",))

    program = owner.call(re.escape(program_call))
    _, (*statements, call) = owner.blocks[program]
    copied = re.search(r"Command::get_program\((?:copy|move) (_\d+)\)", call)[1]
    assert f"{copied} = &_1;" in statements, (owner.name, call)
    diagnostic = owner.call(re.escape(diagnostic_call))
    for target in (program, diagnostic):
        owner.check_unwind(target, abort, (report, "_1"), before=(supervise_call,), forbidden=(release_call,))
    assert list(owner.at(diagnostic, before=(supervise_call, program_call), forbidden=(release_call,)))

    released = owner.call(re.escape(release_call))
    _, (*statements, call) = owner.blocks[released]
    moved = re.search(r"std::mem::drop::<Command>\((?:copy|move) (_\d+)\)", call)[1]
    assert moved == "_1" or f"{moved} = move _1;" in statements
    owner.check_unwind(released, abort, (report,), before=(supervise_call,))
    assert list(owner.at(owner.call(r"^return;$"), before=(release_call,)))

    driver = Body(mir, r"^launch::run\(_1: &mut P,")
    protect = "<P as Parent>::protect(copy _1,"
    driver.call(re.escape(protect))
    child = unique(re.findall(r"debug child => (_\d+);", driver.body), "supervised child owner")
    account = driver.call(r"\baccount::<")
    call = driver.blocks[account][1][-1]
    ref = re.search(r"\(copy (_\d+), move _\d+,", call)[1]
    group = driver.call(r"process::group::Group::shared\(")
    assert f"{ref} = &mut {child};" in driver.blocks[group][1], (driver.name, call)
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
            f"({owner}.0: std::path::PathBuf)",
            f"({owner}.1: std::path::PathBuf)",
            f"({owner}.3: tempfile::TempDir)",
        )

    before = (">::snapshot(",) if signature.startswith(r"^file\(") else ()
    forbidden = (">::resize(", ">::write(") if before else ()
    body.check_unwind(target, abort, drops, before=before, forbidden=forbidden)


PUBLICATION = r"<I as Publication<P, H, C, E>>::"


def acquisition(body, method, owner):
    # Follow the returned H through the verified, value-preserving error
    # adapter, then the compiler's Result success projection and moves.
    step = body.blocks[body.call(PUBLICATION + method + r"\(")][1][-1]
    raw = re.match(r"(_\d+) = ", step)[1]
    step = body.blocks[re.search(RETURN, step)[1]][1][-1]
    adapted = re.fullmatch(
        rf"(_\d+) = publication::io::<H, E>\({PLACE}, (?:copy|move) {raw}\).*", step
    )[1]
    step = body.blocks[re.search(RETURN, step)[1]][1][-1]
    branch = re.fullmatch(
        rf"(_\d+) = <Result<H, PublicationError<E>> as Try>::branch\((?:copy|move) {adapted}\).*", step
    )[1]
    selector = body.blocks[re.search(RETURN, step)[1]][1]
    flag = re.fullmatch(rf"(_\d+) = discriminant\({branch}\);", selector[0])[1]
    success = re.fullmatch(rf"switchInt\((?:copy|move) {flag}\) -> \[0: (bb\d+), .*\];", selector[1])[1]
    projections = [line for line in body.blocks[success][1]
                   if not re.fullmatch(r"_\d+ = const (?:false|true);", line)]
    temporary = re.fullmatch(rf"(_\d+) = move \(\({branch} as Continue\)\.0: H\);", projections[0])[1]
    bind = (success, f"{owner} = move {temporary};")
    assert projections[1] == bind[1], (method, bind)
    return bind


def publication_retirement(mir):
    outer = Body(mir, r"^publish\(_1: &mut I")
    delegate = outer.call(r"publish_in_scope::<")
    _, (*statements, call) = outer.blocks[delegate]
    assert not statements, ("effects before the publication scope", statements)
    assert re.match(r"_0 = publish_in_scope::<.*>\(copy _1, copy _2, copy _3, copy _4, (?:copy|move) _5\) ->", call), call
    resume = re.search(RETURN, call)[1]
    assert outer.blocks[resume] == (False, ["return;"]), ("effects after the publication scope", outer.name)

    body = Body(mir, r"^publish_in_scope\(_1: &mut I")
    staged, parent = (unique(re.findall(rf"debug {name} => (_\d+);", body.body), name)
                      for name in ("file", "parent"))
    bindings = {acquisition(body, "open", staged): staged,
                acquisition(body, "parent", parent): parent}
    borrows = dict(re.findall(rf"(_\d+) = &({staged}|{parent});", body.body))
    owners = re.compile(rf"\b(?:{staged}|{parent})\b")
    aliases = re.compile(r"\b(?:" + "|".join(borrows) + r")\b")
    calls = {
        "open": ((), None),
        "stat": ((staged,), 1),
        "edit": ((staged,), 1),
        "lookup": ((staged,), None),
        "parent": ((staged,), None),
        "destination": ((staged, parent), 1),
        "rename": ((staged, parent), 2),
    }
    returned = set()

    def walk(block, flags, live=(), closed=(), result=False, seen=frozenset()):
        assert block not in seen, (body.name, "returning control-flow cycle", block)
        cleanup, (*statements, exit) = body.blocks[block]
        assert not cleanup, (body.name, block)
        flags = body.after(statements, flags)
        for line in (*statements, exit):
            if re.search(r"\b_0\b", line):
                assert not result and line.startswith("_0 = "), ("report overwritten or borrowed", line)
                result = True
            if owner := bindings.get((block, line)):
                assert not result and owner not in (*live, *closed), ("duplicate owner", owner)
                live += (owner,)
            elif drop := re.match(DROP, line):
                if owners.fullmatch(drop[1]):
                    assert result and live and drop[1] == live[-1], ("early or out-of-order close", live, line)
                    closed += (live[-1],)
                    live = live[:-1]
                assert not aliases.search(line), ("dropped publication borrow", line)
            elif borrow := re.fullmatch(r"(_\d+) = &(_\d+);", line):
                if owners.fullmatch(borrow[2]):
                    assert borrow[2] in live and not result, ("borrow outside owner lifetime", line)
                assert not aliases.search(borrow[2]), ("escaped publication borrow", line)
            elif call := re.search(PUBLICATION + r"(\w+)\((.*)\) ->", line):
                method, operands = call.groups()
                if method == "sync":
                    expected, index = ((staged, parent) if parent in live else (staged,)), 1
                else:
                    expected, index = calls[method]
                assert live == expected and not result, (method, "publication owner lifetime", live)
                arguments = operands.split(", ")
                used = [(i, borrows[name]) for i, arg in enumerate(arguments)
                        if (match := re.fullmatch(PLACE, arg)) and (name := match[1]) in borrows]
                assert not owners.search(operands), (method, "moved publication owner", operands)
                assert used == ([] if index is None else [(index, live[-1])]), (method, used)
                assert len(aliases.findall(operands)) == len(used), (method, "escaped publication borrow", operands)
            else:
                assert not owners.search(line) and not aliases.search(line), ("escaped publication owner or borrow", line)
        if exit == "return;":
            assert result and not live, ("unretired publication owner", live)
            returned.add(closed)
        for following in successors(exit, flags):
            walk(following, flags, live, closed, result, seen | {block})

    walk("bb0", {})
    assert returned == {(), (staged,), (parent, staged)}, (body.name, returned)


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
    call = public.call(r"output::produce::<")
    _, (delegate,) = public.blocks[call]
    assert call == "bb0" and re.fullmatch(
        r"_0 = output::produce::<.*>\(copy _1, copy _2, (?:copy|move) _3, (?:copy|move) _4\) -> .*", delegate
    ), (public.name, delegate)
    assert public.blocks[re.search(RETURN, delegate)[1]] == (False, ["return;"]), public.name

    output = Body(mir, r"^output::produce\(")
    call = output.call(r"reservation::produce::<")
    _, (*statements, delegate) = output.blocks[call]
    captures = re.fullmatch(
        r"_0 = reservation::produce::<.*>\((?:copy _\d+, ){5}(?:copy|move) (_\d+), (?:copy|move) (_\d+), (?:copy|move) (_\d+)\) -> .*",
        delegate,
    )
    assert captures, (output.name, delegate)
    build, scratch, editor = captures.groups()
    assert any(re.fullmatch(rf"{build} = {{closure@.*}} {{ command: move _3 }};", line) for line in statements), (output.name, build)
    assert f"{scratch} = Option::<ScratchDirectory>::None;" in statements, (output.name, scratch)
    assert editor == "_4" or f"{editor} = move _4;" in statements, (output.name, editor)
    assert output.blocks[re.search(RETURN, delegate)[1]] == (False, ["return;"]), output.name


def terminal_retirement(mir, abort):
    choice = Body(mir, r"^choose\(_1: &mut T\) -> process::group::Group$")
    owner = unique(re.findall(r"(_\d+) = move \(\(_\d+ as Some\)\.0: <T as .*Terminal>::Handle\);",
                              choice.body), "terminal owner")
    assert f"debug tty => {owner};" in choice.body, choice.name
    group = choice.call(r"<T as Terminal>::process_group\(")
    retire = choice.call(r"<T as Terminal>::release_tty\(")
    observe = choice.call(r"<T as Terminal>::foreground_group\(")
    for target, method in ((observe, "foreground_group"), (retire, "release_tty")):
        _, (*moves, call) = choice.blocks[target]
        taken = re.search(rf"::{method}\(copy _1, {PLACE}\) ->", call)[1]
        assert taken == owner or f"{taken} = move {owner};" in moves, call
        choice.check_unwind(target, abort, ())
    call = choice.blocks[group][1][-1]
    pgid = re.fullmatch(r"(_\d+) = <T as Terminal>::process_group\(copy _1\) -> .*", call)
    assert pgid, call
    decision = re.search(RETURN, call)[1]
    _, (compare, branch) = choice.blocks[decision]
    positive = re.fullmatch(rf"(_\d+) = Le\(copy {pgid[1]}, const 0_i32\);", compare)
    assert positive and branch == f"switchInt(move {positive[1]}) -> [0: {observe}, otherwise: {retire}];"
    call = choice.blocks[retire][1][-1]
    assert choice.blocks[re.search(RETURN, call)[1]][1][0] == "_0 = process::group::Group::ChildLed;"
    choice.check_unwind(group, abort, (owner,))
    streams = choice.call(r"probe_standard::<T>\(")
    choice.check_unwind(streams, abort, (), before=("::foreground_group(",),
                        forbidden=("::release_tty(", f"drop({owner})"))

    release = Body(mir, r"::release_tty\(_1: &mut LinuxLaunch, _2: std::fs::File\)")
    release.call(r"std::mem::drop::<std::fs::File>\((?:move|copy) _2\)")

    # The pinned wrapper consumes the File in rustix, before converting the
    # result to an Option. rustix borrows only inside that owning callee.
    foreground = Body(mir, r"::foreground_group\(_1: &mut LinuxLaunch, _2: std::fs::File\)")
    tcgetpgrp = foreground.call(r"rustix::termios::tcgetpgrp::<std::fs::File>")
    assert re.search(r"tcgetpgrp::<std::fs::File>\((?:move|copy) _2\)", foreground.blocks[tcgetpgrp][1][-1])
    option = foreground.call(r"Result::<rustix::process::Pid, Errno>::ok\(")
    assert list(foreground.at(option, ("tcgetpgrp::<std::fs::File>",)))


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
    # after discard. Each lifting adapter must give its callee ownership.
    for route, captured, callee in (
        ("response::visit", "visit", "visit_until"),
        ("visit_until", "visit", "response::walk"),
        ("rewrite", "edit", "rewrite_until"),
    ):
        body = Body(mir, rf"^{route}\(")
        assignment, call = body.blocks["bb0"][1]
        owner = re.fullmatch(rf"(_\d+) = \{{closure@.*\}} \{{ {captured}: move _4 \}};", assignment)
        assert owner and f"= {callee}::<" in call and f", move {owner[1]}) ->" in call, route

    # Follow the actual normal edges of the partial move and discard.
    def returning(method, *patterns):
        body = Body(mir, rf"^response::<impl .*>::{method}\(_1: Walker<S, F>\)")
        block = "bb0"
        for pattern in patterns:
            cleanup, lines = body.blocks[block]
            assert not cleanup and re.fullmatch(pattern + r" -> \[.*\];", " ".join(lines)), (method, lines)
            block = re.search(RETURN, lines[-1])[1]
        assert body.blocks[block] == (False, ["return;"]), method
        return body

    take = returning(
        "into_files",
        r"_0 = move \(_1\.2: staged::Owners<.*>\); drop\(\(_1\.0: S\)\)",
        r"drop\(\(_1\.4: F\)\)",
    )
    take.check_unwind_edge(take.blocks["bb0"][1][-1], {}, abort, ("(_1.4: F)",))
    returning(
        "discard",
        r"_3 = <Walker<S, F> as Session<.*>>::into_files\(copy _1\)",
        r"_2 = std::mem::drop::<Owners<.*>>\(move _3\)",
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
    returned = unique(
        (block for block, (cleanup, lines) in reservation.blocks.items()
         if not cleanup and lines[-1] == "return;"),
        (reservation.name, "ordinary return"),
    )
    reservation_failure(reservation, reserve_block, returned, abort)
    reservation_forwarding(mir)
    terminal_retirement(mir, abort)
    supervised_parent(mir, abort)

    build = reservation.call(r"Builder<<A as (?:reservation::)?Reservation>::Path>>::command\(")
    _, (*statements, call) = reservation.blocks[build]
    borrow, owner = unique(
        ((ref[1], ref[2]) for line in statements
         if (ref := re.fullmatch(r"(_\d+) = &\((_\d+)\.1: .*\);", line))),
        (reservation.name, "borrow of the built output path"),
    )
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
    _, (discriminant, branch) = reservation.blocks[re.search(RETURN, call)[1]]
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
    block = reservation.call(r"= gate::<R, G, \(Reserved")
    _, (*statements, call) = reservation.blocks[block]
    pair = re.search(r", move (_\d+), const false\) ->", call)[1]
    moved, editor = unique(
        (fields.groups() for line in statements
         if (fields := re.fullmatch(rf"{pair} = \(move (_\d+), move (_\d+)\);", line))),
        (reservation.name, "producer callback fields"),
    )
    assert f"{moved} = move {owner};" in statements, (reservation.name, owner, moved)
    assert f"{editor} = move _8;" in statements, (reservation.name, editor)

    gate = Body(mir, r"^gate\(_1: &mut R, _2: &mut G,")
    assert "debug callback => _5;" in gate.body, gate.name
    finish_call = gate.call(r"= finish_gate::<")
    _, (*statements, call) = gate.blocks[finish_call]
    callback = re.search(r", (?:copy|move) (_\d+)\) ->", call)[1]
    assert callback == "_5" or f"{callback} = move _5;" in statements, (gate.name, call)

    finish = Body(mir, r"^finish_gate\(_1: &mut G,")
    assert "debug callback => _4;" in finish.body, finish.name
    discards = [lines for _, lines in finish.blocks.values() if "Resources<C>>::discard(" in lines[-1]]
    assert len(discards) == 2, (finish.name, discards)
    for *statements, call in discards:
        callback = re.search(r"::discard\((?:copy|move) _1, (?:copy|move) (_\d+)\) ->", call)[1]
        assert callback == "_4" or f"{callback} = move _4;" in statements, (finish.name, call)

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
        (r"^publish_in_scope\(_1: &mut I", r"\bPublication<P, H, C, E>>::edit\(", ("file",)),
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
        (r"::edit_checked\(_1: &std::fs::File", r"= edit_checked::<std::fs::File,", ()),
        (r"^edit_checked\(_1: &mut I,", r"\bEditing<H, E, C, R>>::invoke\(", ()),
        (r"::invoke\(_1: &mut FileInspection,", r"\bFnOnce<.*>>::call_once\(", ()),
        (r"::edit_checked::\{closure#0\}\(", r"\bFnOnce<.*>>::call_once\(", ()),
        (r"::publish\(_1: PendingOutput,", r"\bReserved::<PathBuf, TempDir>::publish::<", ("pending",)),
        (r"^reservation::produce\(", r"\bReserved::<<A as reservation::Reservation>::Path, .*>::publish::<", ("reserved",)),
        (r"::publish\(_1: &Reserved<P, D>,", r"= publish::<P, H, C,", ()),
        (r"^output::produce\(", r"\breservation::produce::<Filesystem, Filesystem, .*std::fs::File>\(", ()),
        (r"::publish_output\(_1: &.*\bTool(?:<.*>)?,", r"\boutput::produce::<", ()),
        (r"^direct::produce\(", r"\bedit_admitted::<P, H, C,", ()),
        (r"^edit_admitted\(", r"\bdirect::edit::<P, H, C,", ()),
        (r"^edit_after\(", r"\bdirect::produce::<'_, PathBuf, std::fs::File,", ("_3",)),
        (r"::edit_output\(_1: &.*\bTool(?:<.*>)?,", r"\bedit_after::<", ()),
    ):
        boundary(mir, abort, signature, call, drops, file=drops == ("file",))
    publication_retirement(mir)
    direct_preflight_retirement(mir)
    direct_file_retirement(mir)
    print(f"{path.name}: parent signal unwind, terminal retirement, reservation, builder, editor, direct file and publication cleanup laws hold")


def direct_file_retirement(mir):
    # Follow both open variants through the pinned Result/Try moves. An
    # accepted handle is borrowed for cleanup or consumed by explicit close.
    body = Body(mir, r"^direct::edit\(")
    opened = body.call(r"^_28 = .*::open\(copy _1, copy _2\)")
    source = "(((_28 as Ok).0: (H, file_identity::Entry)).0: H)"
    assert "debug file => _29;" in body.body
    start = re.search(RETURN, body.blocks[opened][1][-1])[1]
    pending = [(start, {"_28": reply}, None if reply else source, False) for reply in (0, 1)]
    reached = set()
    visited = set()
    while pending:
        block, flags, live, result = pending.pop()
        state = block, tuple(sorted(flags.items())), live, result
        if state in visited:
            continue
        visited.add(state)
        cleanup, (*statements, exit) = body.blocks[block]
        assert not cleanup
        flags = body.after(statements, flags)
        if f"_36 = move {source};" in statements:
            assert live == source and "_45 = (copy _36, copy _38);" in statements
            assert "_32 = Result::<(H, file_identity::Entry), DirectEditCause<E>>::Ok(move _45);" in statements
            live = "_32"
        if " as Try>::branch(move _32)" in exit:
            assert exit.startswith("_31 = ")
            if live == "_32":
                live = "_31"
        if "::update(" in exit:
            assert live == "_31" and "_49 = move ((_31 as Continue).0: (H, file_identity::Entry));" in statements
            assert "_29 = copy (_49.0: H);" in statements
            live = "_29"
        if "::update(" in exit or "::unlink(" in exit:
            borrow = unique((line.split()[0] for line in statements if line.endswith(" = &_29;")), exit)
            assert live == "_29" and re.search(rf"copy {borrow}[,)]", exit), ("borrow after release", block, exit)
            reached.add("unlink" if "::unlink(" in exit else "update")
        elif "::lookup(" in exit:
            assert live == "_29", ("lookup after release", block)
        elif "::close(" in exit:
            transfer = unique((line.split()[0] for line in statements if line.endswith(" = move _29;")), exit)
            assert live == "_29" and f"move {transfer})" in exit
            reached.add("close")
            live = None
        result |= any(line.startswith("_0 = ") for line in (*statements, exit))
        if drop := re.match(DROP, exit):
            if drop[1] == "_4":
                assert not live, ("editor dropped before file", block)
            else:
                assert result and live == drop[1], ("early or duplicate drop", block, live, exit)
                reached.add(live)
                live = None
        if exit == "return;":
            assert result and not live, ("unretired direct file", block, live)
        if re.fullmatch(LOCAL, exit):
            flags = body.after((exit,), flags)
        pending.extend((child, flags, live, result) for child in successors(exit, flags))
    assert reached == {"update", "unlink", "close", source, "_29"}, reached


def direct_preflight_retirement(mir):
    produce = Body(mir, r"^direct::produce\(")
    assert "debug editor => _6;" in produce.body and "debug launch => _4;" in produce.body
    rejected = produce.call(r"::from_residual\(")
    returned = produce.call(r"^return;")
    command = produce.call(r"^drop\(_4\)")
    edit = "drop(_6)"
    launch = "drop(_4)"
    forbidden = ("gate::<", "edit_admitted::<")
    failures = list(produce.at(rejected, before=("::lookup(", " = direct::observe::"),
                               forbidden=(*forbidden, edit, launch)))
    assert failures, (produce.name, "unreachable preflight rejection")
    for flags in failures:
        exit = produce.blocks[rejected][1][-1]
        entry = (re.search(RETURN, exit)[1], flags)
        assert list(produce.at(command, before=(edit,), forbidden=forbidden, entry=entry))
        assert list(produce.at(returned, before=(edit, launch), forbidden=forbidden, entry=entry))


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
