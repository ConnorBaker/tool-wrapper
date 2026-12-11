//! Reference order for one run. Index file observations by occurrence so
//! repeated opens of the same spelling can return different contents.

use super::paths;
use crate::staged::OpenFile;
use std::sync::Arc;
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

    // Sequential expansion keeps callback selection in the same composition
    // as the observable effects, including edits that select the original bytes.
    pub(super) struct Expansion {
        pub trace: Trace,
        pub changed: bool,
        pub missed_rebase: bool,
    }

    impl Expansion {
        pub(super) open spec fn empty() -> Self {
            Self { trace: Seq::empty(), changed: false, missed_rebase: false }
        }
        pub(super) open spec fn event(e: Event) -> Self {
            Self { trace: seq![e], changed: e matches Event::Word(w) && w.replacement is Some, missed_rebase: false }
        }
        pub(super) open spec fn then(self, next: Self) -> Self {
            Self { trace: self.trace + next.trace, changed: self.changed || next.changed,
                missed_rebase: self.missed_rebase || next.missed_rebase }
        }
    }
    // A run contributes its ordered effects, the value emitted at this level,
    // and the occurrence identities of the files that this value names.
    pub(super) struct Run<T> {
        pub expansion: Expansion,
        pub out: T,
        pub owners: Registrations,
        pub admitted: bool,
    }

    impl<T> Run<T> {
        pub(super) open spec fn empty(out: T, admitted: bool) -> Self {
            Self { expansion: Expansion::empty(), out, owners: Set::empty(), admitted }
        }
    }

    impl Run<Words> {
        pub(super) open spec fn then(self, rest: Self) -> Self {
            Self { expansion: self.expansion.then(rest.expansion), out: self.out + rest.out,
                owners: self.owners.union(rest.owners), admitted: self.admitted && rest.admitted }
        }
    }

    pub(super) type Children = spec_fn(int, Seq<u8>) -> Expansion;
    // A child is identified by its parent, argument group, and starting byte
    // in the group's path list. No filesystem snapshot is assumed.
    pub(super) type Address = Seq<(int, int)>;

    pub(super) enum Role {
        Word(Observation),
        Files(paths::List),
    }

    pub(super) struct Group {
        pub end: int,
        pub prefix: Seq<u8>,
        pub role: Role,
    }

    // Observation at registration. The slot and byte image describe the same
    // owner as the returned procfs path, before a consumer can mutate it.
    pub(super) struct Image {
        pub path: Seq<u8>,
        pub slot: u32,
        pub description: int,
        pub bytes: Seq<u8>,
        pub words: Words,
    }

    pub(super) struct Source {
        // Input returned by the load driver at this include occurrence.
        pub input: Option<super::load::Input>,
        pub argv: Words,
        pub base: Option<Seq<u8>>,
        pub image: Image,
        pub encodes: spec_fn(Words, Seq<u8>) -> bool,
        pub ordinary: spec_fn(Seq<u8>) -> bool,
        pub group: spec_fn(int) -> Option<Group>,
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

    // Internal response registrations only. Files staged by an adapter callback
    // are committed separately and need not contain response-file syntax.
    pub(super) struct Registration {
        pub address: Address,
        pub depth: nat,
        pub image: Image,
    }
    pub(super) type Registrations = Set<Registration>;
    pub(super) open spec fn backs<F: OpenFile>(owner: Arc<F>, image: Image) -> bool {
        &&& owner.slot() == image.slot
        &&& owner.description() == image.description
        &&& owner.bytes() == image.bytes
    }

    pub(super) open spec fn has_owner<F: OpenFile>(owners: Seq<Arc<F>>, occurrence: Registration) -> bool {
        exists|i:int| 0 <= i < owners.len() && #[trigger] backs(owners[i], occurrence.image)
    }

    pub(super) open spec fn backed<F: OpenFile>(registrations: Registrations, owners: Seq<Arc<F>>) -> bool {
        forall|occurrence: Registration| #[trigger] registrations.contains(occurrence) ==> has_owner(owners, occurrence)
    }

    pub(super) proof fn keep_owners<F: OpenFile>(registrations: Registrations, old: Seq<Arc<F>>, current: Seq<Arc<F>>)
        requires backed(registrations,old), super::replay::prefix(old,current),
        ensures backed(registrations,current),
    {
        assert forall|occurrence: Registration| #[trigger] registrations.contains(occurrence) implies has_owner(current,occurrence) by {
            let i = choose|i:int| 0 <= i < old.len() && #[trigger] backs(old[i],occurrence.image);
            assert(current[i] == old[i]);
        }
    }

    pub(super) proof fn register_owner<F: OpenFile>(registrations: Registrations, owners: Seq<Arc<F>>,
        occurrence: Registration, owner: Arc<F>)
        requires backed(registrations,owners), backs(owner,occurrence.image),
        ensures backed(registrations.insert(occurrence),owners.push(owner)),
    {
        let current = owners.push(owner);
        keep_owners(registrations,owners,current);
        assert(current[owners.len() as int] == owner);
        assert(has_owner(current,occurrence));
    }

    pub(super) open spec fn registrations_grow(before: Registrations, after: Registrations) -> bool {
        &&& before.subset_of(after)
        &&& forall|r: Registration| #[trigger] after.contains(r) && !before.contains(r) ==>
            completed_image(after,r)
    }

    pub(super) open spec fn complete(kept: Registrations, plan: Plan, depth: nat, words: Words) -> bool {
        let run = plan.remaining(depth, 0);
        words.len() == plan.source().argv.len() && words == run.out && run.admitted && run.owners.subset_of(kept)
    }

    pub(super) open spec fn completed_image(kept: Registrations, r: Registration) -> bool {
        exists|plan:Plan| #[trigger] complete(kept, plan, r.depth, r.image.words) &&
            valid_image(plan.source()) && plan.registration(r.depth) == r
    }

    pub(super) proof fn add_registration(before: Registrations, plan: Plan, depth: nat)
        requires valid_image(plan.source()), complete(before, plan, depth, plan.source().image.words),
        ensures registrations_grow(before, before.insert(plan.registration(depth))),
    {
        let r = plan.registration(depth);
        let after = before.insert(r);
        assert(complete(after,plan,r.depth,r.image.words) && plan.registration(r.depth) == r);
        assert(exists|witness:Plan| #[trigger] complete(after,witness,r.depth,r.image.words) &&
            valid_image(witness.source()) && witness.registration(r.depth) == r);
    }

    pub(super) proof fn join_registrations(a: Registrations, b: Registrations, c: Registrations)
        requires registrations_grow(a,b), registrations_grow(b,c),
        ensures registrations_grow(a,c),
    {
        assert forall|r: Registration| #[trigger] c.contains(r) && !a.contains(r) implies completed_image(c,r) by {
            if b.contains(r) {
                let plan = choose|plan:Plan| #[trigger] complete(b,plan,r.depth,r.image.words) &&
                    valid_image(plan.source()) && plan.registration(r.depth) == r;
                assert(complete(c,plan,r.depth,r.image.words));
            }
        }
    }

    impl Plan {
        pub(super) open spec fn source(self) -> Source { (self.sources)(self.address) }

        pub(super) open spec fn child(self, group: int, start: int) -> Plan {
            Plan { sources: self.sources, address: self.address.push((group, start)), replay: self.replay }
        }

        pub(super) open spec fn registration(self, depth:nat) -> Registration {
            Registration { address: self.address, depth, image: self.source().image }
        }

        pub(super) open spec fn group(self, index: int) -> Group {
            (self.source().group)(index)->Some_0
        }

        pub(super) open spec fn list(self, index: int) -> paths::List {
            self.group(index).role->Files_0
        }

        pub(super) open spec fn has_list(self, index: int, input: Seq<u8>, separator: Option<u8>) -> bool {
            (self.source().group)(index) matches Some(site) &&
                site.role matches Role::Files(list) && list.describes(input, separator)
        }

        // An ordinary group may replace its final word. An include group
        // renders its selected original spans and retains the files it names.
        pub(super) open spec fn emit(self, depth: nat, index: int) -> Run<Words>
            decreases depth, 3int,
        {
            let source = self.source();
            let group = self.group(index);
            let preserved = source.argv.subrange(index, group.end - 1);
            let original = source.argv[group.end - 1];
            match group.role {
                Role::Word(event) => {
                    let word = match event.replacement { Some(v) => group.prefix + v, None => original };
                    Run { expansion: Expansion::event(Event::Word(event)), out: preserved.push(word),
                        owners: Set::empty(), admitted: event.replacement is None || (!word.contains(0) && (source.ordinary)(word)) }
                },
                Role::Files(list) => {
                    let run = paths::fields(self, depth, index, 0);
                    Run { expansion: run.expansion, owners: run.owners, admitted: run.admitted,
                        out: preserved.push(match run.edit(list.input) {
                            paths::PathEdit::Keep => original,
                            paths::PathEdit::Rebase(bytes) | paths::PathEdit::Stage(bytes) => group.prefix + bytes,
                        }) }
                },
            }
        }

        pub(super) open spec fn remaining(self, depth: nat, index: int) -> Run<Words>
            decreases depth, 4int, self.source().argv.len() - index,
        {
            let source = self.source();
            if index < 0 || index >= source.argv.len() { Run::empty(Seq::empty(), index == source.argv.len()) }
            else {
                match (source.group)(index) {
                    Some(group) if index < group.end <= source.argv.len() =>
                        self.emit(depth, index).then(self.remaining(depth, group.end)),
                    _ => Run::empty(Seq::empty(), false),
                }
            }
        }

        pub(super) open spec fn children(self, depth: nat, group: int) -> Children
            decreases depth, 0int,
        {
            |start:int, word:Seq<u8>| if depth > 0 {
                let child = self.child(group, start);
                let subtree = child.remaining((depth - 1) as nat,0).expansion;
                Expansion::event(Event::Read(child.address,paths::resolved(self.source().base,word)))
                    .then(Expansion { missed_rebase: false, ..subtree })
            } else { Expansion::empty() }
        }
    }

    // Instantiate the same storage/encoder call that Walker uses for GNU.
    // The read-back slice is a kernel observation of the registered file.
    fn gnu_staged_input<N, D: crate::staged::Storage<N>>(
        storage: &mut D, files: &mut crate::staged::Owners<Arc<D::File>>, name: N,
        words: &[Vec<u8>], readback: &[u8],
    ) {
        use crate::staged::OpenFile;
        let accepts = |w: &Vec<u8>| -> (r: bool)
            ensures r == !w@.contains(0),
        { super::bounds::nul_free(w.as_slice()) };
        let ghost before = files.0@;
        let result = crate::staged::encode_store(storage, files, name, words, accepts, crate::quoting::double_quoted_lines);
        if let Ok(Some(path)) = result {
            assert forall|i:int| 0 <= i < words.len() implies !(#[trigger] words@[i]@.contains(0)) by {
                assert(accepts.ensures((&words@[i],), true));
            }
            let ghost owner = files.0@.last();
            assert(files.0@ == before.push(owner));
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
            assert(files.0@ == before);
        }
    }

}
