//! Correspondence of a completed GNU traversal with Nixpkgs' recursive expander.
//! File observations are per occurrence, so reopening the same spelling may yield new bytes.
use super::{Address, Event, Observation, Plan, Role, Trace, Words};
use crate::{load, paths, quoting::tujob_gnu as lexer, replay};
use vstd::prelude::*;

verus! {
    type Bytes = Seq<u8>;
    type Files = spec_fn(Address, Bytes) -> Option<Bytes>;

    spec fn classified(word: Bytes, role: Role) -> bool {
        if word.len() > 1 && word[0] == b'@' { role matches Role::Files(list) && list.describes(word.skip(1), None) }
        else { role matches Role::Word(e) && e.word == seq![word] }
    }

    // The concrete classification used by Gnu::next satisfies the site law for
    // any callback replacement. Only ordinary words contribute callback events.
    fn grouping(argv: &[Vec<u8>], Ghost(replacement): Ghost<Option<Bytes>>)
        requires argv.len() > 0,
    {
        let g = crate::bounds::gnu_group(argv);
        proof {
            let role = match g.kind {
                crate::option::Kind::Word(w) => Role::Word(Observation { word: seq![w@], replacement }),
                crate::option::Kind::Files { paths, separator } => Role::Files(
                    paths::List { input: paths@, separator, field: |_| Ok(None), encode: |_| None }),
            };
            assert(g.words == 1 && classified(argv@[0]@, role));
        }
    }

    // Gnu inherits Syntax's plain scanner. With no separator, a nonempty
    // include's sole field opens exactly the original bytes.
    spec fn whole(f:Result<Option<crate::bounds::IncludeField>,()>, len:nat) -> bool {
        f matches Ok(Some(field)) && field.span.start == 0 && field.span.end == len && field.next == len && field.decoded is None
    }

    fn gnu_fields(path:&[u8])
        requires path.len() > 0,
    {
        let first = crate::bounds::IncludeField::plain(path, None, 0);
        assert(whole(Ok(first),path@.len()));
        let last = crate::bounds::IncludeField::plain(path, None, path.len());
        assert(last is None);
    }

    // The vendor leaves a name literal when fopen fails (including an empty name).
    // Fuel gives a finite include depth without modeling the vendor's C stack.
    spec fn vendor(files: Files, at: Address, argv: Words, depth: nat, i: int) -> Option<Words>
        decreases depth, argv.len() - i,
    {
        if i < 0 || i >= argv.len() { Some(Seq::empty()) }
        else {
            let word = argv[i];
            let site = at.push((i, 0));
            let opened = if word.len() > 1 && word[0] == b'@' { files(site, word.skip(1)) } else { None };
            let head = match opened {
                None => Some(seq![word]),
                Some(bytes) if depth > 0 => vendor(files, site, lexer::tokens(bytes), (depth-1) as nat, 0),
                _ => None,
            };
            match (head, vendor(files, at, argv, depth, i+1)) {
                (Some(a), Some(b)) => Some(a + b),
                _ => None,
            }
        }
    }

    // Bind a successful regular-file read to the vendor open and to GNU's decode
    // and identity prepare operations. child_input is the production load contract.
    spec fn matched_read(files: Files, child: Plan, spelling: Bytes) -> bool {
        let src = child.source();
        src.input matches Some(data) && {
            &&& exists|before: usize, after: usize| #[trigger]
                load::child_input(data, false, spelling, data.source, src.argv, before, after)
            &&& files(child.address, data.source) == Some(data.contents)
            &&& lexer::decoded(data.contents, data.decoded)
            &&& data.decoded == data.prepared
        }
    }

    // GNU groups one NUL-free argv word per call. Word visitors observe that word, and an
    // include has one path field and uses the invocation directory at every level.
    // The predicate binds only reached groups, never the accumulated output.
    spec fn matches_gnu(p: Plan, files: Files, depth: nat, i: int) -> bool
        decreases depth, p.source().argv.len() - i,
    {
        let src = p.source();
        if i < 0 || i >= src.argv.len() { true } else {
            let word = src.argv[i];
            let group = (src.group)(i);
            &&& !word.contains(0)
            &&& group matches Some(site) && site.end == i+1 && classified(word, site.role)
            &&& if word.len() > 1 && word[0] == b'@' {
                let child = p.child(i, 0);
                &&& src.base is None && depth > 0
                &&& whole((p.list(i).field)(0), word.skip(1).len())
                &&& (p.list(i).field)(word.skip(1).len() as int) == Ok(None)
                &&& matched_read(files, child, word.skip(1))
                &&& matches_gnu(child, files, (depth-1) as nat, 0)
            } else { true }
            &&& matches_gnu(p, files, depth, i+1)
        }
    }

    spec fn arguments(t: Trace) -> Words {
        t.filter(|e:Event| e is Word).map_values(|e:Event| e->Word_0.word[0])
    }

    proof fn arguments_join(a:Trace,b:Trace)
        ensures arguments(a+b) == arguments(a)+arguments(b),
    {
        Trace::filter_distributes_over_add(a,b,|e:Event| e is Word);
        assert(arguments(a+b) =~= arguments(a)+arguments(b));
    }

    proof fn ignore(e:Event)
        requires !(e is Word),
        ensures arguments(seq![e]) == Words::empty(),
    {
        reveal_with_fuel(Seq::filter,2);
        assert(seq![e].drop_last() =~= Seq::empty());
        assert(arguments(seq![e]) =~= Words::empty());
    }

    #[verifier::rlimit(24)]
    proof fn expansion(p: Plan, files: Files, depth: nat, i: int)
        requires matches_gnu(p, files, depth, i),
        ensures vendor(files, p.address, p.source().argv, depth, i) == Some(arguments(p.remaining(depth,i).expansion.trace)),
        decreases depth, p.source().argv.len() - i,
    {
        let src = p.source();
        if 0 <= i < src.argv.len() {
            let word = src.argv[i];
            expansion(p, files, depth, i+1);
            let suffix = p.remaining(depth, i+1).expansion.trace;
            let head = if word.len() > 1 && word[0] == b'@' {
                let child = p.child(i, 0);
                let path = word.skip(1);
                let data = child.source().input->Some_0;
                lexer::decoded_tokens(data.contents, data.decoded);
                expansion(child, files, (depth-1) as nat, 0);
                let children = p.children(depth,i);
                let list = p.list(i);
                assert(list.input == path);
                let end = Event::NextField(p.address,i,path.len() as int);
                let begin = Event::NextField(p.address,i,0);
                let read = Event::Read(child.address,path);
                let subtree = child.remaining((depth-1) as nat,0).expansion.trace;
                let child_events = children(0,path).trace;
                assert(paths::fields(p,depth,i,path.len() as int).expansion.trace =~= seq![end]);
                let f = (list.field)(0)->Ok_0->Some_0;
                assert(f.filename(path) =~= path);
                assert(paths::fields(p,depth,i,0).expansion.trace =~= seq![begin]+(child_events+seq![end]));
                assert(child_events == seq![read]+subtree);
                ignore(begin); ignore(read); ignore(end);
                arguments_join(seq![read],subtree);
                arguments_join(child_events,seq![end]);
                arguments_join(seq![begin],child_events+seq![end]);
                paths::fields(p,depth,i,0).expansion.trace
            } else {
                let w = seq![Event::Word(p.group(i).role->Word_0)];
                reveal_with_fuel(Seq::filter,2);
                assert(w.drop_last() =~= Seq::empty());
                assert(arguments(w) =~= seq![word]);
                w
            };
            assert(p.emit(depth,i).expansion.trace == head);
            assert(p.remaining(depth,i).expansion.trace == head + suffix);
            arguments_join(head,suffix);
        } else {
            assert(arguments(Seq::empty()) =~= Seq::<Bytes>::empty());
        }
    }

    // Invoke the production driver. A successful callback sequence projects to
    // the vendor's words for matching successful opens. An error or break may
    // stop earlier, after a prefix of the same words.
    fn walk<F, I: replay::Traversal<F>>(io: &mut I, frame: &mut F, depth: u8, Ghost(files): Ghost<Files>)
        -> (r: Result<bool, I::Error>)
        requires old(io).progress().fault is None, I::argv(old(frame)) == I::plan(old(frame)).source().argv,
            matches_gnu(I::plan(old(frame)),files,depth as nat,0),
        ensures vendor(files, I::plan(old(frame)).address, I::argv(old(frame)), depth as nat, 0)
            matches Some(expected) && {
                let added = arguments(final(io).progress().visits.skip(old(io).progress().visits.len() as int));
                replay::prefix(added, expected) && (r is Ok ==> expected == added)
            },
    {
        let ghost p = I::plan(frame);
        let ghost before = io.progress().visits;
        let r = replay::walk(io,frame,depth);
        proof {
            expansion(p, files, depth as nat, 0);
            let added = io.progress().visits.skip(before.len() as int);
            let trace = p.remaining(depth as nat, 0).expansion.trace;
            assert forall|i: int| 0 <= i < added.len() implies #[trigger] added[i] == trace[i] by {
                let index = before.len() + i;
                assert(io.progress().visits[index] == (before + trace)[index]);
            }
            assert(added + trace.skip(added.len() as int) =~= trace);
            arguments_join(added,trace.skip(added.len() as int));
            if r is Ok { assert(added =~= trace); }
        }
        r
    }
}
