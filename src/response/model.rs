//! Reference order for one run. Index file observations by occurrence so
//! repeated opens of the same spelling can return different contents.

use super::paths;
use vstd::prelude::*;

#[path = "../../proof/gnu_expansion.rs"]
mod gnu_expansion;

verus! {
    pub(super) type Words = Seq<Seq<u8>>;

    // The observer can project a borrowed syntax value to any byte words.
    pub(super) struct Observation {
        pub word: Words,
        pub replacement: Option<Seq<u8>>,
    }
    pub(super) enum Event {
        NextField(Address, int, int),
        Read(Address, Seq<u8>),
        Word(Observation),
    }
    pub(super) type Trace = Seq<Event>;

    pub(super) open spec fn changes(trace: Trace) -> bool {
        trace.filter(|e: Event| e matches Event::Word(w) && w.replacement is Some).len() > 0
    }

    pub(super) proof fn no_word(e:Event)
        requires !(e is Word), ensures !changes(seq![e]),
    {
        reveal_with_fuel(Seq::filter,2);
        assert(seq![e].drop_last() =~= Seq::empty());
    }

    pub(super) proof fn changes_join(a: Trace, b: Trace)
        ensures changes(a + b) == (changes(a) || changes(b)),
    {
        Trace::filter_distributes_over_add(a, b, |e: Event| e matches Event::Word(w) && w.replacement is Some);
    }
    pub(super) type Children = spec_fn(int, Seq<u8>) -> Trace;
    // A child is identified by its parent, argument group, and starting byte
    // in the group's path list. No filesystem snapshot is assumed.
    pub(super) type Address = Seq<(int, int)>;

    pub(super) enum Role {
        Word(Observation),
        Files(Seq<u8>, Option<u8>),
    }

    // Observation at registration. The slot and byte image describe the same
    // owner as the returned procfs path, before a consumer can mutate it.
    pub(super) struct Image {
        pub path: Seq<u8>,
        pub slot: u32,
        pub bytes: Seq<u8>,
        pub words: Words,
    }

    pub(super) struct Source {
        // Input returned by the load driver at this include occurrence.
        pub input: Option<super::load::Input>,
        pub argv: Words,
        pub base: Option<Seq<u8>>,
        pub prefix: spec_fn(int) -> Seq<u8>,
        pub image: Image,
        pub encodes: spec_fn(Words, Seq<u8>) -> bool,
        pub ordinary: spec_fn(Seq<u8>) -> bool,
        pub group: spec_fn(int) -> Option<(int, Role)>,
        // Each occurrence observes its own parser and field spelling.
        pub fields: spec_fn(int) -> paths::Fields,
        pub encode_file: spec_fn(int) -> paths::Encoder,
    }

    #[verifier::opaque]
    pub(super) open spec fn valid_image(source: Source) -> bool {
        let image = source.image;
        &&& image.slot >= 3 && crate::staged::names_slot(image.path, image.slot)
        &&& (source.encodes)(image.words, image.bytes)
    }

    pub(super) struct Plan {
        pub sources: spec_fn(Address) -> Source,
        pub address: Address,
        pub replay: bool,
    }

    // Check the final word, including each staged path, against the original group.
    #[verifier::opaque]
    pub(super) open spec fn last_word(kept: Registrations, plan: Plan, depth: nat, start: int, next: int, output: Seq<u8>) -> bool {
        let source = plan.source();
        let original = source.argv[next - 1];
        (source.group)(start) matches Some((end, role)) && end == next && match role {
            Role::Word(event) => match event.replacement {
                None => output == original,
                Some(value) => output == (source.prefix)(start) + value &&
                    !output.contains(0) && (source.ordinary)(output),
            },
            Role::Files(bytes, sep) => exists|log: Seq<paths::Visit>|
                #[trigger] paths::renders(kept, plan, depth, start, bytes, sep, log, original, output),
        }
    }

    // Internal response registrations only. Files staged by an adapter callback
    // are committed separately and need not contain response-file syntax.
    pub(super) type Registrations = Set<(Plan, nat)>;
    pub(super) open spec fn registrations_grow(before: Registrations, after: Registrations) -> bool {
        &&& before.subset_of(after)
        &&& forall|r: (Plan, nat)| #[trigger] after.contains(r) && !before.contains(r) ==>
            valid_image(r.0.source()) && complete(after, r.0, r.1, r.0.source().image.words)
    }

    #[verifier::opaque]
    pub(super) open spec fn group_output(kept: Registrations, plan: Plan, depth: nat, start: int, next: int, segment: Words) -> bool {
        &&& 0 <= start < next <= plan.source().argv.len()
        &&& segment.len() == next - start
        &&& segment.drop_last() == plan.source().argv.subrange(start, next - 1)
        &&& last_word(kept, plan, depth, start, next, segment.last())
    }

    // A finished group records the owners it relied on. Earlier groups have
    // their own witnesses, so extending ownership preserves the whole prefix.
    #[verifier::opaque]
    pub(super) open spec fn assembled(kept: Registrations, plan: Plan, depth: nat, words: Words) -> bool
        decreases words.len(),
    {
        words.len() == 0 || exists|start: int, owners: Registrations|
            0 <= start < words.len() && owners.subset_of(kept) &&
            #[trigger] group_output(owners, plan, depth, start, words.len() as int, words.skip(start)) &&
            assembled(owners, plan, depth, words.take(start))
    }

    pub(super) open spec fn complete(kept: Registrations, plan: Plan, depth: nat, words: Words) -> bool {
        words.len() == plan.source().argv.len() && assembled(kept, plan, depth, words)
    }

    proof fn retain(before: Registrations, after: Registrations, plan: Plan, depth: nat, words: Words)
        requires before.subset_of(after), assembled(before, plan, depth, words),
        ensures assembled(after, plan, depth, words),
    {
        reveal(assembled);
        if words.len() > 0 {
            let (start, owners) = choose|start: int, owners: Registrations|
                0 <= start < words.len() && owners.subset_of(before) &&
                #[trigger] group_output(owners, plan, depth, start, words.len() as int, words.skip(start)) &&
                assembled(owners, plan, depth, words.take(start));
            assert(owners.subset_of(after));
        }
    }

    pub(super) proof fn add_registration(before: Registrations, r: (Plan, nat))
        requires valid_image(r.0.source()), complete(before, r.0, r.1, r.0.source().image.words),
        ensures registrations_grow(before, before.insert(r)),
    { retain(before, before.insert(r), r.0, r.1, r.0.source().image.words); }

    pub(super) proof fn join_registrations(a: Registrations, b: Registrations, c: Registrations)
        requires registrations_grow(a,b), registrations_grow(b,c),
        ensures registrations_grow(a,c),
    {
        assert forall|r: (Plan,nat)| #[trigger] c.contains(r) && !a.contains(r) implies
            valid_image(r.0.source()) && complete(c, r.0, r.1, r.0.source().image.words) by {
            if b.contains(r) { retain(b,c,r.0,r.1,r.0.source().image.words); }
        }
    }

    pub(super) proof fn append_group(before: Registrations, after: Registrations, plan: Plan, depth: nat,
        words: Words, start: int)
        requires before.subset_of(after), 0 <= start < words.len(),
            assembled(before, plan, depth, words.take(start)),
            group_output(after, plan, depth, start, words.len() as int, words.skip(start)),
        ensures assembled(after, plan, depth, words),
    {
        retain(before, after, plan, depth, words.take(start));
        reveal(assembled);
    }

    impl Plan {
        pub(super) open spec fn source(self) -> Source { (self.sources)(self.address) }

        pub(super) open spec fn child(self, group: int, start: int) -> Plan {
            Plan { sources: self.sources, address: self.address.push((group, start)), replay: self.replay }
        }

        pub(super) open spec fn list(self, index: int) -> Option<(Seq<u8>, Option<u8>)> {
            match (self.source().group)(index) {
                Some((_, Role::Files(bytes, sep))) => Some((bytes, sep)),
                _ => None,
            }
        }

        // Ordinary groups contribute one event. Include groups expand their
        // child occurrences before the next group in this frame.
        pub(super) open spec fn remaining(self, depth: nat, index: int) -> Trace
            decreases depth, 1int, self.source().argv.len() - index,
        {
            let source = self.source();
            if index < 0 || index >= source.argv.len() { Seq::empty() }
            else {
                match (source.group)(index) {
                    Some((next, role)) if index < next <= source.argv.len() => {
                        let head = match role {
                            Role::Word(value) => seq![Event::Word(value)],
                            Role::Files(input, _) => paths::field_words((self.address,index),(source.fields)(index), input, 0, self.children(depth, index)),
                        };
                        head + self.remaining(depth, next)
                    },
                    _ => Seq::empty(),
                }
            }
        }

        pub(super) open spec fn children(self, depth: nat, group: int) -> Children
            decreases depth, 0int,
        {
            |start:int, word:Seq<u8>| if depth > 0 {
                let child = self.child(group, start);
                seq![Event::Read(child.address,paths::resolved(self.source().base,word))]
                    + child.remaining((depth - 1) as nat,0)
            } else { Seq::empty() }
        }
    }

    // Instantiate the same storage/encoder call that Walker uses for GNU.
    // The read-back slice is a kernel observation of the registered file.
    fn gnu_staged_input<N, D: crate::staged::Storage<N>>(
        storage: &D, files: &mut Vec<std::sync::Arc<D::File>>, name: N,
        words: &[Vec<u8>], readback: &[u8],
    ) {
        use crate::staged::OpenFile;
        let accepts = |w: &Vec<u8>| -> (r: bool)
            ensures r == !w@.contains(0),
        { super::bounds::nul_free(w.as_slice()) };
        let ghost before = files@;
        let result = crate::staged::encode_store(storage, files, name, words, accepts, crate::quoting::double_quoted_lines);
        if let Ok(Some(path)) = result {
            assert forall|i:int| 0 <= i < words.len() implies !(#[trigger] words@[i]@.contains(0)) by {
                assert(accepts.ensures((&words@[i],), true));
            }
            let ghost owner = files@.last();
            assert(files@ == before.push(owner));
            assert(owner.slot() >= 3 && owner.offset() == 0 && crate::staged::names_slot(path@, owner.slot()));
            let ghost argv = crate::quoting::word_bytes(words@);
            assert(owner.bytes() == crate::quoting::encoded_lines(argv));
            assert(crate::quoting::gnu_represents(owner.bytes(), argv));
            assert(owner.bytes().len() == crate::quoting::line_bytes(argv));
            assert(owner.bytes().len() <= 3 * argv.len() + 2 * crate::quoting::payload(argv));
            let decoded = crate::quoting::split_gnu(readback);
            assert(readback@ == owner.bytes() ==> (decoded matches Some(argv) &&
                crate::quoting::word_bytes(argv@) == crate::quoting::word_bytes(words@)));
            assert(readback@ == owner.bytes() ==> crate::quoting::tujob_gnu::tokens(readback@) == argv) by {
                if readback@ == owner.bytes() { crate::quoting::tujob_gnu::accepted(readback, decoded->Some_0); }
            }
        } else {
            assert(files@ == before);
        }
    }

}
