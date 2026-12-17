//! Set close-on-exec on retained handles after exec fails, or clear it before launch.

use super::staged::{Duplicate, OpenFile};
use std::sync::Arc;
#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, std_specs::iter::IteratorSpec};

verus! {
    // Each open descriptor has one open file description and one FD_CLOEXEC bit.
    #[verus::trusted]
    pub(super) struct Descriptor {
        pub description: int,
        pub close_on_exec: bool,
    }
    pub(super) type DescriptorTable = Map<u32, Descriptor>;

    pub(super) trait Table {
        spec fn table(&self) -> DescriptorTable;
    }

    pub(super) open spec fn first_vacancy(table: DescriptorTable, minimum: u32, slot: u32) -> bool {
        &&& minimum <= slot && !table.contains_key(slot)
        &&& forall|lower:u32| minimum <= lower < slot ==> #[trigger] table.contains_key(lower)
    }

    pub(super) open spec fn duplicated_table<F: OpenFile,E>(
        before: DescriptorTable, after: DescriptorTable, source: &F, result: Result<F,E>,
    ) -> bool {
        match result {
            Ok(copy) => {
                &&& before.contains_key(source.slot()) && before[source.slot()].description == source.description()
                &&& copy.slot() <= i32::MAX && first_vacancy(before,3,copy.slot())
                &&& after == before.insert(copy.slot(), Descriptor { description: source.description(), close_on_exec: true })
            },
            Err(_) => after == before,
        }
    }

    pub(super) open spec fn retains(before: DescriptorTable, after: DescriptorTable) -> bool {
        forall|slot:u32| #[trigger] before.contains_key(slot) ==>
            after.contains_key(slot) && after[slot] == before[slot]
    }

    pub(super) proof fn transitive_retention(start: DescriptorTable, middle: DescriptorTable, end: DescriptorTable)
        requires retains(start,middle), retains(middle,end),
        ensures retains(start,end),
    {}

    pub(crate) open spec fn captured_bindings<F: OpenFile>(captures: Seq<Seq<F>>, table: DescriptorTable) -> bool {
        forall|i:int,j:int| 0 <= i < captures.len() && 0 <= j < captures[i].len() ==> {
            let owner = #[trigger] captures[i][j];
            &&& owner.slot() >= 3 && table.contains_key(owner.slot())
            &&& table[owner.slot()].description == owner.description()
        }
    }

    pub(super) proof fn preserve_captures<F: OpenFile>(
        captures: Seq<Seq<F>>, before: DescriptorTable, after: DescriptorTable,
    )
        requires captured_bindings(captures,before), retains(before,after),
        ensures captured_bindings(captures,after),
    {}

    pub(super) proof fn duplicate_capture<F: OpenFile,E>(
        prior: Seq<Seq<F>>, owners: Seq<F>, before: DescriptorTable, after: DescriptorTable, file: &F,
    )
        requires captured_bindings(prior,before), owners.len() == 1,
            super::staged::duplicate_of(file,&owners[0]),
            duplicated_table::<F,E>(before,after,file,Ok(owners[0])),
        ensures captured_bindings(prior.push(owners),after),
    {
        assert(retains(before,after));
        preserve_captures(prior,before,after);
        assert forall|i:int,j:int| 0 <= i < prior.push(owners).len() && 0 <= j < prior.push(owners)[i].len()
            implies {
                let owner = #[trigger] prior.push(owners)[i][j];
                owner.slot() >= 3 && after.contains_key(owner.slot()) && after[owner.slot()].description == owner.description()
            } by {
                if i == prior.len() {
                    assert(prior.push(owners)[i] == owners);
                } else {
                    assert(prior.push(owners)[i] == prior[i]);
                }
            }
    }

    pub(super) type Calls<E> = Seq<(u32, Result<(), E>)>;

    pub(super) open spec fn after_exec(slot: u32, table: DescriptorTable) -> Option<int> {
        if table.contains_key(slot) && !table[slot].close_on_exec { Some(table[slot].description) } else { None }
    }

    pub(super) open spec fn named_description(path: Seq<u8>, table: DescriptorTable) -> Option<int> {
        let slot = crate::decimal::number(path.skip(super::staged::PROC_SELF_FD@.len() as int)) as u32;
        if super::staged::names_slot(path,slot) { after_exec(slot,table) } else { None }
    }

    pub(super) open spec fn succeeded<E>(log: Calls<E>, slot: u32) -> bool {
        log.contains((slot, Ok(())))
    }

    pub(super) open spec fn after_flags(before: DescriptorTable, selected: spec_fn(u32) -> bool, close: bool) -> DescriptorTable {
        Map::new(before.dom(), |s:u32|
            Descriptor { close_on_exec: if selected(s) { close } else { before[s].close_on_exec }, ..before[s] })
    }

    // A repeated slot has the requested bit as soon as any call to it succeeds.
    pub(super) open spec fn after_pass<E>(before: DescriptorTable, log: Calls<E>, close: bool) -> DescriptorTable {
        after_flags(before, |s:u32| succeeded(log,s), close)
    }

    pub(super) open spec fn addressed<F: OpenFile,E>(owners: Seq<F>, log: Calls<E>, before: DescriptorTable) -> bool {
        &&& log.len() <= owners.len()
        &&& forall|j: int| 0 <= j < log.len() ==> {
            let slot = (#[trigger] log[j]).0;
            &&& slot == owners[j].slot()
            &&& log[j].1 is Ok ==> before.contains_key(slot) && before[slot].description == owners[j].description()
        }
    }

    pub(super) open spec fn successes<E>(log: Calls<E>, n: int) -> bool {
        forall|j: int| 0 <= j < n ==> (#[trigger] log[j]).1 is Ok
    }

    pub(super) open spec fn pass_result<E>(log: Calls<E>) -> Result<(),E> {
        log.fold_left(Ok(()), |prior: Result<(),E>, call:(u32,Result<(),E>)|
            if prior is Ok { call.1 } else { prior })
    }

    pub(super) open spec fn marked<F: OpenFile>(file: F, table: DescriptorTable, close: bool) -> bool {
        table.contains_key(file.slot()) && table[file.slot()] == (Descriptor { description: file.description(), close_on_exec: close })
    }

    pub(super) open spec fn captured<F: OpenFile>(owners: Seq<F>, slot: u32) -> bool {
        exists|j:int| 0 <= j < owners.len() && (#[trigger] owners[j].slot()) == slot
    }

    // The command can change only its captured close-on-exec bits. On success,
    // every captured descriptor has the requested bit, including duplicate slots.
    pub(super) open spec fn hook_effect<F: OpenFile>(owners: Seq<F>, before: DescriptorTable,
        after: DescriptorTable, close: bool, complete: bool) -> bool {
        &&& after.dom() == before.dom()
        &&& complete ==> forall|j:int| 0 <= j < owners.len() ==> marked(#[trigger] owners[j],after,close)
        &&& forall|s:u32| before.contains_key(s) ==> {
            &&& (#[trigger] after[s]).description == before[s].description
            &&& after[s] != before[s] ==> captured(owners,s) && after[s].close_on_exec == close
        }
    }

    // Staged inputs and lease duplicates use the same hook above stderr.
    // Neither can make a standard slot selected for closure inheritable again.
    proof fn inherits_with_closed_stdio<F: OpenFile>(owners: Seq<F>, initial: DescriptorTable,
        closed: Set<u32>, after: DescriptorTable)
        requires forall|s:u32| #[trigger] closed.contains(s) ==> s < 3,
            forall|j:int| 0 <= j < owners.len() ==> (#[trigger] owners[j].slot()) >= 3,
            hook_effect(owners,after_flags(initial,|s:u32| closed.contains(s),true),after,false,true),
        ensures forall|s:u32| #[trigger] closed.contains(s) ==> after_exec(s,after) is None,
            forall|j:int| 0 <= j < owners.len() ==>
                after_exec((#[trigger] owners[j].slot()),after) == Some(owners[j].description()),
    {
        let marked = after_flags(initial,|s:u32| closed.contains(s),true);
        assert forall|s:u32| #[trigger] closed.contains(s) && marked.contains_key(s)
            implies after[s] == marked[s] by {
            if captured(owners,s) {
                let j = choose|j:int| 0 <= j < owners.len() && owners[j].slot() == s;
                assert(owners[j].slot() >= 3);
            }
        }
    }

    pub(super) open spec fn flag_pass<F: OpenFile,E>(owners: Seq<F>, before: DescriptorTable,
        after: DescriptorTable, calls: Calls<E>, close: bool, result: Result<(),E>) -> bool {
        &&& addressed(owners,calls,before)
        &&& after == after_pass(before,calls,close) && result == pass_result(calls)
        &&& match result {
            Ok(()) => calls.len() == owners.len() && successes(calls,owners.len() as int) &&
                forall|i:int| 0 <= i < owners.len() ==> marked(#[trigger] owners[i],after,close),
            Err(e) => if close { calls.len() == owners.len() }
                else { calls.last().1 == Err(e) && successes(calls,calls.len() - 1) },
        }
    }

    pub(super) open spec fn set_bit<E>(table: DescriptorTable, slot: u32, close: bool, r: Result<(),E>) -> DescriptorTable {
        after_flags(table, |s:u32| s == slot && r is Ok, close)
    }

    proof fn extend<E>(initial: DescriptorTable, prior: DescriptorTable, log: Calls<E>, slot: u32, close: bool, r: Result<(),E>)
        requires prior == after_pass(initial,log,close),
        ensures set_bit(prior,slot,close,r) == after_pass(initial,log.push((slot,r)),close),
    {
        broadcast use vstd::seq_lib::lemma_seq_contains_after_push;
        if let Ok(unit) = r { assert(unit == ()); }
        assert(set_bit(prior,slot,close,r) =~= after_pass(initial,log.push((slot,r)),close));
    }

    pub(super) proof fn project_pass<F: OpenFile,E>(owners: Seq<F>, before: DescriptorTable,
        after: DescriptorTable, calls: Calls<E>, close: bool, r: Result<(),E>)
        requires flag_pass(owners,before,after,calls,close,r),
        ensures hook_effect(owners,before,after,close,r is Ok),
    {
        assert forall|s:u32| before.contains_key(s) && (#[trigger] after[s]) != before[s] implies captured(owners,s) by {
            let j = choose|j:int| 0 <= j < calls.len() && calls[j] == (s,Ok(()));
            assert(calls[j].0 == owners[j].slot());
        }
    }

    // Assumes the retained descriptors were private at entry and the table was
    // stable between enable and restore. A successful restore erases every
    // change, even if enabling stopped partway through the captured files.
    pub(super) proof fn failed_exec_restores_table<F: OpenFile>(owners: Seq<F>,
        entry: DescriptorTable, enabled: DescriptorTable, restored: DescriptorTable, enable_ok:bool)
        requires hook_effect(owners,entry,enabled,false,enable_ok),
            hook_effect(owners,enabled,restored,true,true),
            forall|s:u32| entry.contains_key(s) && captured(owners,s) ==> (#[trigger] entry[s]).close_on_exec,
        ensures restored == entry,
    {
        assert(restored =~= entry);
    }
}

proof_trait! {
    trait DescriptorFlags {
        spec {
            type Actor: crate::native_commit::Observations;
            spec fn actor(&self) -> Self::Actor;
            spec fn table(&self) -> DescriptorTable;
            spec fn calls(&self) -> Calls<Self::Error>;
            spec fn frame(&self) -> Self::Frame;
        }
        type Error;
        type File: OpenFile;
        type Frame;

        fn set(&mut self, file: &Self::File, close: bool) -> (r: Result<(),Self::Error>) {
            ensures final(self).calls() == old(self).calls().push((file.slot(),r)),
                r is Ok ==> old(self).table().contains_key(file.slot()) && old(self).table()[file.slot()].description == file.description(),
                final(self).table() == set_bit(old(self).table(),file.slot(),close,r),
                final(self).frame() == old(self).frame(),
                crate::native_commit::retains(&old(self).actor(),&final(self).actor()),
        }
    }
}

verus! {
    proof fn batch_prefix<F>(batches:Seq<Arc<Vec<F>>>,n:int)
        requires 0<=n<=batches.len(),
        ensures batch_owners(batches.take(n)).is_prefix_of(batch_owners(batches)),
    {
        let view=|batch:Arc<Vec<F>>| batch@;
        let prefix=batches.take(n).map_values(view);
        let suffix=batches.skip(n).map_values(view);
        assert(batches.map_values(view) =~= prefix+suffix);
        vstd::seq_lib::lemma_flatten_concat(prefix,suffix);
    }

    spec fn progressed<F:OpenFile,E>(owners:Seq<F>,initial:DescriptorTable,current:DescriptorTable,
        calls:Calls<E>,close:bool,r:Result<(),E>) -> bool {
        &&& addressed(owners,calls,initial)
        &&& current==after_pass(initial,calls,close) && r==pass_result(calls)
        &&& r is Ok ==> successes(calls,calls.len() as int)
        &&& !close && r is Err ==> calls.last().1==r && successes(calls,calls.len()-1)
    }

    proof fn completed<F:OpenFile,E>(owners:Seq<F>,initial:DescriptorTable,current:DescriptorTable,
        calls:Calls<E>,close:bool,r:Result<(),E>)
        requires progressed(owners,initial,current,calls,close,r),
            (close || r is Ok) ==> calls.len()==owners.len(),
        ensures flag_pass(owners,initial,current,calls,close,r),
            hook_effect(owners,initial,current,close,r is Ok),
    {
        assert forall|j:int| r is Ok && 0<=j<owners.len() implies marked(#[trigger] owners[j],current,close) by {
            if let Ok(unit)=calls[j].1 { assert(unit==()); }
            assert(calls[j]==(owners[j].slot(),Ok(())));
            assert(succeeded(calls,owners[j].slot()));
        }
        project_pass(owners,initial,current,calls,close,r);
    }

}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires progressed(owners@,initial@,old(io).table(),old(io).calls(),close,status),
        old(io).calls().len()<owners@.len(), *file==owners@[old(io).calls().len() as int], close || status is Ok,
    ensures progressed(owners@,initial@,final(io).table(),final(io).calls(),close,r),
        final(io).calls().len()==old(io).calls().len()+1, final(io).frame()==old(io).frame(),
        crate::native_commit::retains(&old(io).actor(),&final(io).actor()),
))]
fn apply_flag<D: DescriptorFlags>(
    io: &mut D,
    file: &D::File,
    close: bool,
    status: Result<(), D::Error>,
    #[cfg(verus_keep_ghost)] owners: Ghost<Seq<D::File>>,
    #[cfg(verus_keep_ghost)] initial: Ghost<DescriptorTable>,
) -> Result<(), D::Error> {
    let r = io.set(file, close);
    proof! {
        extend(initial@,old(io).table(),old(io).calls(),file.slot(),close,r);
        assert(io.calls().drop_last() =~= old(io).calls());
    }
    status.and(r)
}

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires old(io).calls().len() == 0,
    ensures flag_pass(files@,old(io).table(),final(io).table(),final(io).calls(),close,result),
        hook_effect(files@,old(io).table(),final(io).table(),close,result is Ok),
        final(io).frame() == old(io).frame(), crate::native_commit::retains(&old(io).actor(),&final(io).actor()),
))]
#[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
pub(super) fn set_flags<D: DescriptorFlags>(
    io: &mut D,
    files: &HookFiles<D::File>,
    close: bool,
) -> Result<(), D::Error> {
    proof_decl! { let ghost initial=io.table(); let ghost all=files@; }
    proof! { assert(initial =~= after_pass(initial,io.calls(),close)); }
    let mut status = Ok(());
    match files {
        HookFiles::Owned(file) => {
            status = apply_flag(
                io,
                file,
                close,
                status,
                #[cfg(verus_keep_ghost)]
                verus_exec_expr!(Ghost(all)),
                #[cfg(verus_keep_ghost)]
                verus_exec_expr!(Ghost(initial)),
            );
            proof! { assert(io.calls().len()==all.len()); }
        }
        HookFiles::Shared(batches) => {
            #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
                invariant iter.iter.obeys_prophetic_iter_laws(), iter.seq() == batches@.as_ref(),
                    io.calls().len()==batch_owners(batches@.take(iter.index())).len(),
                    progressed(all,initial,io.table(),io.calls(),close,status), close || status is Ok,
                    io.frame()==old(io).frame(), crate::native_commit::retains(&old(io).actor(),&io.actor()),
                ensures io.calls().len()==all.len(),
            ))]
            for batch in batches {
                proof_decl! { let ghost i=iter.index(); let ghost base=io.calls().len() as int; }
                proof! {
                    batches@.lemma_flat_map_take_append(|batch:Arc<Vec<D::File>>| batch@,i as int);
                    assert(all == batch_owners(batches@));
                    assert(*batch == batches@[i as int]);
                    assert(batch_owners(batches@.take(i as int+1)) =~= batch_owners(batches@.take(i as int))+batch@);
                    batch_prefix(batches@,i as int+1);
                    assert(base+batch@.len()<=all.len());
                    assert(batch_owners(batches@.take(i as int))+batch@ =~= all.take(base+batch@.len()));
                }
                #[cfg_attr(verus_keep_ghost, verus_spec(
                    invariant j<=batch.len(), io.calls().len()==base+j,
                        base==batch_owners(batches@.take(i as int)).len(),
                        batch_owners(batches@.take(i as int))+batch@ =~= all.take(base+batch@.len()),
                        base+batch@.len()<=all.len(),
                        progressed(all,initial,io.table(),io.calls(),close,status), close || status is Ok,
                        io.frame()==old(io).frame(), crate::native_commit::retains(&old(io).actor(),&io.actor()),
                    ensures io.calls().len()==base+batch@.len(),
                ))]
                for j in 0..batch.len() {
                    proof_decl! { let ghost before=io.actor(); }
                    proof! {
                        let prefix = batch_owners(batches@.take(i as int));
                        assert((prefix+batch@)[base+j] == (batch@)[j as int]);
                        assert(all.take(base+batch@.len())[base+j] == all[base+j]);
                    }
                    status = apply_flag(
                        io,
                        &batch[j],
                        close,
                        status,
                        #[cfg(verus_keep_ghost)]
                        verus_exec_expr!(Ghost(all)),
                        #[cfg(verus_keep_ghost)]
                        verus_exec_expr!(Ghost(initial)),
                    );
                    proof! { crate::native_commit::retain(&old(io).actor(),&before,&io.actor()); }
                    if !close && status.is_err() {
                        proof! { completed(all,initial,io.table(),io.calls(),close,status); }
                        return status;
                    }
                }
            }
            proof! {
                assert(batches@.take(batches@.len() as int) =~= batches@);
                assert(io.calls().len()==all.len());
            }
        }
    }
    proof! { completed(all,initial,io.table(),io.calls(),close,status); }
    status
}

// The command owns this snapshot. In a spawned child mutations to the hook
// and descriptor flags are process-local. A returning in-place exec leaves
// the armed hook in the original process until the Command is dropped.
pub(crate) struct Hook<F> {
    files: HookFiles<F>,
    armed: bool,
}

// Staged files are shared with tools and other commands. A supervised
// lease is one fresh File moved into one callback.
pub(super) enum HookFiles<F> {
    Shared(Vec<Arc<Vec<F>>>),
    Owned(F),
}

verus! {
    pub(super) open spec fn batch_owners<F>(batches:Seq<Arc<Vec<F>>>) -> Seq<F> {
        batches.flat_map(|batch:Arc<Vec<F>>| batch@)
    }

    impl<F> View for HookFiles<F> {
        type V = Seq<F>;
        open(super) spec fn view(&self) -> Self::V {
            match self {
                Self::Shared(files) => batch_owners(files@),
                Self::Owned(file) => seq![*file],
            }
        }
    }
    impl<F: OpenFile> Hook<F> {
        pub(super) closed spec fn owner_storage(&self) -> HookFiles<F> { self.files }
        pub(super) open spec fn owners(&self) -> Seq<F> { self.owner_storage()@ }
        pub(super) open spec fn owned(&self) -> bool { self.owner_storage() is Owned }
        pub(super) closed spec fn armed(&self) -> bool { self.armed }

        #[cfg(verus_keep_ghost)]
        pub(super) fn into_retained(self) -> (files:HookFiles<F>)
            ensures files == self.owner_storage(),
        { self.files }
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<F: OpenFile> Hook<F> {
    #[cfg_attr(verus_keep_ghost, verus_spec(hook =>
        ensures hook.owners() == batch_owners(files@), !hook.armed(), !hook.owned(),
            hook.owner_storage() matches HookFiles::Shared(retained) && retained@ == files@,
    ))]
    pub(super) fn capture(files: &[Arc<Vec<F>>]) -> Self {
        let mut owned = Vec::with_capacity(files.len());
        owned.extend_from_slice(files);
        proof! { assert(owned@ =~= files@); }
        Self {
            files: HookFiles::Shared(owned),
            armed: false,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(io).calls().len() == 0,
        ensures final(self).owner_storage() == old(self).owner_storage(),
            final(self).owners() == old(self).owners(), final(self).owned() == old(self).owned(), final(self).armed(),
            flag_pass(old(self).owners(),old(io).table(),final(io).table(),final(io).calls(),false,r),
            hook_effect(old(self).owners(),old(io).table(),final(io).table(),false,r is Ok),
            final(io).frame() == old(io).frame(),
            crate::native_commit::retains(&old(io).actor(),&final(io).actor()),
            r is Ok ==> forall|i: int, path: Seq<u8>|
                0 <= i < old(self).owners().len() && #[trigger] super::staged::names_slot(path, old(self).owners()[i].slot()) ==>
                named_description(path, final(io).table()) == Some(old(self).owners()[i].description()),
    ))]
    pub(super) fn enable<D: DescriptorFlags<File = F>>(
        &mut self,
        io: &mut D,
    ) -> Result<(), D::Error> {
        // Arm before the first fcntl, including the case of a partial pass.
        self.armed = true;
        set_flags(io, &self.files, false)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(io).calls().len() == 0,
        ensures final(self).owner_storage() == old(self).owner_storage(),
            final(self).owners() == old(self).owners(), final(self).owned() == old(self).owned(), !final(self).armed(),
            final(io).frame() == old(io).frame(),
            crate::native_commit::retains(&old(io).actor(),&final(io).actor()),
            if old(self).armed() {
                flag_pass(old(self).owners(),old(io).table(),final(io).table(),final(io).calls(),true,r)
            } else { *final(io) == *old(io) && r is Ok },
            old(self).armed() ==> hook_effect(old(self).owners(),old(io).table(),final(io).table(),true,r is Ok),
    ))]
    pub(super) fn restore<D: DescriptorFlags<File = F>>(
        &mut self,
        io: &mut D,
    ) -> Result<(), D::Error> {
        if self.armed {
            self.armed = false;
            set_flags(io, &self.files, true)
        } else {
            Ok(())
        }
    }
}

proof_trait! {
    pub(crate) trait HookTarget {
        spec {
            type Image;
            spec fn rejects_input(&self) -> bool;
            type Streams;
            spec fn stdio(&self) -> Self::Streams;
            spec fn image(&self) -> Self::Image;
            spec fn with_lease(image:Self::Image,owners:Seq<Self::File>) -> Self::Image;
            spec fn captures(&self) -> Seq<Seq<Self::File>>;
            spec fn invocation(&self) -> (int,Option<i32>);
            type Registration;
            spec fn registrations(&self) -> Seq<Self::Registration>;
            spec fn snapshot(entry:Self::Registration) -> Option<Hook<Self::File>>;
        }
        type File: OpenFile;
        fn install(&mut self, hook: Hook<Self::File>) -> (r: ()) {
            requires !hook.armed(),
            ensures final(self).invocation() == old(self).invocation(),
                final(self).rejects_input() == old(self).rejects_input(),
                final(self).stdio() == old(self).stdio(),
                final(self).image() == Self::with_lease(old(self).image(),hook.owners()),
                final(self).captures() == old(self).captures().push(hook.owners()),
                final(self).registrations().len() > 0,
                final(self).registrations().drop_last() == old(self).registrations(),
                Self::snapshot(final(self).registrations().last()) == Some(hook),
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(
    ensures final(command).invocation() == old(command).invocation(),
        final(command).captures() == if files.len() == 0 { old(command).captures() }
        else { old(command).captures().push(batch_owners(files@)) },
))]
pub(crate) fn attach<C: HookTarget>(command: &mut C, files: &[Arc<Vec<C::File>>]) {
    if !files.is_empty() {
        command.install(Hook::capture(files));
    }
}

verus! {
    // The unmodified registration prefix includes every caller closure
    // and the armed bit of every already installed owner.
    pub(crate) open spec fn appended<C:HookTarget>(
        prior:Seq<C::Registration>, now:Seq<C::Registration>, owners:Seq<C::File>,
    ) -> bool {
        &&& now.len() > 0 && now.drop_last() == prior
        &&& C::snapshot(now.last()) matches Some(hook) && hook.owned() && !hook.armed() && hook.owners() == owners
    }

    pub(crate) open spec fn supplied_image<C:HookTarget>(before:&C,after:&C,borrowed:bool) -> C::Image {
        if borrowed { C::with_lease(before.image(),after.captures().last()) } else { before.image() }
    }

    pub(crate) open spec fn lease_capture<F: OpenFile>(
        lease: F, before: Seq<Seq<F>>, after: Seq<Seq<F>>,
    ) -> bool {
        let owners = after.last();
        &&& after == before.push(owners) && owners.len() == 1
        &&& super::staged::duplicate_of(&lease,&owners[0])
    }
}

// Take an independent close-on-exec slot before child stdio setup can
// redirect or close the original lease descriptor.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures final(command).invocation() == old(command).invocation(),
        final(command).rejects_input() == old(command).rejects_input(),
        final(command).stdio() == old(command).stdio(),
        match r {
            Err(error) => *final(command) == *old(command)
                && old(duplicate).duplicates(*lease, Err(error))
                && old(duplicate).duplicate_scope(final(duplicate),lease,Err(error))
                && final(duplicate).table() == old(duplicate).table(),
            Ok(()) => lease_capture(*lease, old(command).captures(), final(command).captures())
                && final(command).image() == supplied_image(old(command),final(command),true)
                && appended::<C>(old(command).registrations(),final(command).registrations(),final(command).captures().last())
                && old(duplicate).duplicates(*lease, Ok(final(command).captures().last()[0]))
                && old(duplicate).duplicate_scope(final(duplicate),lease,Ok(final(command).captures().last()[0]))
                && duplicated_table::<D::File,D::Error>(old(duplicate).table(),final(duplicate).table(),
                    lease, Ok(final(command).captures().last()[0])),
        },
))]
pub(crate) fn attach_lease<D: Duplicate, C: HookTarget<File = D::File>>(
    duplicate: &mut D,
    command: &mut C,
    lease: &D::File,
) -> Result<(), D::Error> {
    command.install(Hook {
        files: HookFiles::Owned(duplicate.above_stdio(lease)?),
        armed: false,
    });
    Ok(())
}
