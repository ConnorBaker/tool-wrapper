//! Correspondence of a completed GNU traversal with Nixpkgs' recursive expander.
//! File observations are per occurrence, so reopening the same spelling may yield new bytes.
use super::{Address, Observation, Plan, Role, Trace, Words};
use crate::{load, paths, quoting::tujob_gnu as lexer, replay};
use vstd::prelude::*;

verus! {
    type Bytes = Seq<u8>;
    type Files = spec_fn(Address, Bytes) -> Option<Bytes>;

    spec fn classified(word: Bytes, role: Role) -> bool {
        if word.len() > 1 && word[0] == b'@' { role == Role::Files(word.skip(1), None) }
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
                crate::option::Kind::Files { paths, separator } => Role::Files(paths@, separator),
            };
            assert(g.words == 1 && classified(argv@[0]@, role));
        }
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
            &&& files(child.address, data.opened) == Some(data.contents)
            &&& lexer::decoded(data.decode_input, data.decoded)
            &&& data.prepare_input == data.prepared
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
            &&& group matches Some((end, role)) && end == i+1 && classified(word, role)
            &&& if word.len() > 1 && word[0] == b'@' {
                let child = p.child(i, 0);
                &&& src.base is None && depth > 0
                &&& matched_read(files, child, word.skip(1))
                &&& matches_gnu(child, files, (depth-1) as nat, 0)
            } else { true }
            &&& matches_gnu(p, files, depth, i+1)
        }
    }

    spec fn arguments(t: Trace) -> Words {
        t.map_values(|e: Observation| e.word[0])
    }

    proof fn expansion(p: Plan, files: Files, depth: nat, i: int)
        requires matches_gnu(p, files, depth, i),
        ensures vendor(files, p.address, p.source().argv, depth, i) == Some(arguments(p.remaining(depth,i))),
        decreases depth, p.source().argv.len() - i,
    {
        let src = p.source();
        if 0 <= i < src.argv.len() {
            let word = src.argv[i];
            expansion(p, files, depth, i+1);
            let suffix = p.remaining(depth, i+1);
            let head = if word.len() > 1 && word[0] == b'@' {
                let child = p.child(i, 0);
                let path = word.skip(1);
                let data = child.source().input->Some_0;
                lexer::decoded_tokens(data.decode_input, data.decoded);
                expansion(child, files, (depth-1) as nat, 0);
                let children = p.children(depth,i);
                paths::split_field(path,None,0,0,path.len() as int,children);
                assert(paths::field_words(path,None,path.len() as int,children) == Seq::empty());
                children(0)
            } else {
                seq![(src.group)(i)->Some_0.1->Word_0]
            };
            assert(arguments(head+suffix) =~= arguments(head)+arguments(suffix));
        } else {
            assert(arguments(Seq::empty()) =~= Seq::<Bytes>::empty());
        }
    }

    // Invoke the production driver. A successful callback sequence projects to
    // the vendor's words for matching successful opens. An error or break may
    // stop earlier, after a prefix of the same words.
    fn walk<F, I: replay::Traversal<F>>(io: &mut I, frame: &mut F, depth: u8, Ghost(files): Ghost<Files>)
        -> (r: Result<bool, I::Error>)
        requires old(io).fault() is None, I::argv(old(frame)) == I::plan(old(frame)).source().argv,
            matches_gnu(I::plan(old(frame)),files,depth as nat,0),
        ensures vendor(files, I::plan(old(frame)).address, I::argv(old(frame)), depth as nat, 0)
            matches Some(expected) && {
                let added = arguments(final(io).visits().skip(old(io).visits().len() as int));
                replay::prefix(added, expected) && (r is Ok ==> expected == added)
            },
    {
        let ghost p = I::plan(frame);
        let ghost before = io.visits();
        let r = replay::walk(io,frame,depth);
        proof {
            expansion(p, files, depth as nat, 0);
            let added = io.visits().skip(before.len() as int);
            let trace = p.remaining(depth as nat, 0);
            assert forall|i: int| 0 <= i < added.len() implies #[trigger] added[i] == trace[i] by {
                let index = before.len() + i;
                assert(io.visits()[index] == (before + trace)[index]);
            }
            if r is Ok { assert(added =~= trace); }
        }
        r
    }
}
