//! Clear close-on-exec on retained inputs in registration order.

use std::fs::File;

#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, std_specs::iter::IteratorSpec};

// A live File supplies its process-local slot for the entire retained lifetime.
proof_trait! {
    pub(crate) trait OpenFile {
        spec {
            spec fn slot(&self) -> u32;
            // Identifies the open file description throughout this owner's lifetime.
            spec fn description(&self) -> int;
            // Snapshot at registration, before the consumer can write through an alias.
            spec fn bytes(&self) -> Seq<u8>;
            spec fn offset(&self) -> int;
            // Snapshot of this descriptor's FD_CLOEXEC flag.
            spec fn close_on_exec(&self) -> bool;
        }
        fn raw_slot(&self) -> (slot:u32) { ensures slot == self.slot(), }
    }
}

verus! {
    // A Linux slot carries the open description, its directory binding (including
    // mount context) when present, and the per-descriptor FD_CLOEXEC bit.
    #[verus::trusted]
    pub(super) struct Descriptor {
        pub description: int,
        pub directory: Option<nat>,
        pub close_on_exec: bool,
    }
    #[verus::trusted]
    pub(super) type DescriptorTable = Map<u32, Descriptor>;

    // Every process observer uses the last cut of its native history.
    pub(super) trait Table {
        spec fn table(&self) -> DescriptorTable;
    }

    impl<K: crate::native_commit::Observations + ?Sized> Table for K {
        open spec fn table(&self) -> DescriptorTable { crate::native_commit::current_slots(self) }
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
                &&& after == before.insert(copy.slot(), Descriptor { close_on_exec: true, ..before[source.slot()] })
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

    pub(crate) open spec fn captured_bindings(captures: Seq<Capture>, table: DescriptorTable) -> bool {
        forall|i:int,j:int| 0 <= i < captures.len() && 0 <= j < captures[i].owners().len() ==> {
            let owner = #[trigger] captures[i].owners()[j];
            &&& owner.slot() >= 3 && table.contains_key(owner.slot())
            &&& table[owner.slot()].description == owner.description()
        }
    }

    pub(super) proof fn preserve_captures(
        captures: Seq<Capture>, before: DescriptorTable, after: DescriptorTable,
    )
        requires captured_bindings(captures,before), retains(before,after),
        ensures captured_bindings(captures,after),
    {}

    pub(super) proof fn duplicate_capture<E>(
        prior: Seq<Capture>, entry: Capture, before: DescriptorTable, after: DescriptorTable, file: &File,
    )
        requires captured_bindings(prior,before), entry.owners().len() == 1,
            super::staged::duplicate_of(file,&entry.owners()[0]),
            duplicated_table::<File,E>(before,after,file,Ok(entry.owners()[0])),
        ensures captured_bindings(prior.push(entry),after),
    {}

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

    // A repeated slot is inheritable as soon as any call to it succeeds.
    pub(super) open spec fn after_pass<E>(before: DescriptorTable, log: Calls<E>) -> DescriptorTable {
        after_flags(before, |s:u32| succeeded(log,s), false)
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

    pub(super) open spec fn enable_reply<E>(calls: Calls<E>) -> Result<(),E> {
        if calls.len() == 0 { Ok(()) } else { calls.last().1 }
    }

    pub(super) open spec fn marked<F: OpenFile>(file: F, table: DescriptorTable, close: bool) -> bool {
        table.contains_key(file.slot()) && table[file.slot()].description == file.description()
            && table[file.slot()].close_on_exec == close
    }

    pub(super) open spec fn captured<F: OpenFile>(owners: Seq<F>, slot: u32) -> bool {
        exists|j:int| 0 <= j < owners.len() && (#[trigger] owners[j].slot()) == slot
    }

    // The command can change only its captured close-on-exec bits. On success,
    // every captured descriptor is inheritable, including repeated slots.
    pub(super) open spec fn hook_effect<F: OpenFile>(owners: Seq<F>, before: DescriptorTable,
        after: DescriptorTable, complete: bool) -> bool {
        &&& after.dom() == before.dom()
        &&& complete ==> forall|j:int| 0 <= j < owners.len() ==> marked(#[trigger] owners[j],after,false)
        &&& forall|s:u32| before.contains_key(s) ==> {
            &&& (#[trigger] after[s]).description == before[s].description
            &&& after[s].directory == before[s].directory
            &&& after[s] != before[s] ==> captured(owners,s) && !after[s].close_on_exec
        }
    }

    // Staged inputs and lease duplicates both clear CLOEXEC above stderr.
    // Neither can make a standard slot selected for closure inheritable again.
    proof fn inherits_with_closed_stdio<F: OpenFile>(owners: Seq<F>, initial: DescriptorTable,
        closed: Set<u32>, after: DescriptorTable)
        requires forall|s:u32| #[trigger] closed.contains(s) ==> s < 3,
            forall|j:int| 0 <= j < owners.len() ==> (#[trigger] owners[j].slot()) >= 3,
            hook_effect(owners,after_flags(initial,|s:u32| closed.contains(s),true),after,true),
        ensures forall|s:u32| #[trigger] closed.contains(s) ==> after_exec(s,after) is None,
            forall|j:int| 0 <= j < owners.len() ==>
                after_exec((#[trigger] owners[j].slot()),after) == Some(owners[j].description()),
    {}

    pub(super) open spec fn enabled<F: OpenFile,E>(owners: Seq<F>, before: DescriptorTable,
        after: DescriptorTable, calls: Calls<E>, result: Result<(),E>) -> bool {
        &&& addressed(owners,calls,before) && after == after_pass(before,calls)
        &&& result == enable_reply(calls)
        &&& successes(calls,calls.len() - 1)
        &&& result is Ok ==> calls.len() == owners.len() && successes(calls,calls.len() as int)
    }

    pub(super) open spec fn set_bit<E>(table: DescriptorTable, slot: u32, close: bool, r: Result<(),E>) -> DescriptorTable {
        after_flags(table, |s:u32| s == slot && r is Ok, close)
    }

    pub(super) proof fn extend<E>(initial: DescriptorTable, prior: DescriptorTable, log: Calls<E>, slot: u32, r: Result<(),E>)
        requires prior == after_pass(initial,log),
        ensures set_bit(prior,slot,false,r) == after_pass(initial,log.push((slot,r))),
    {
        broadcast use vstd::seq_lib::lemma_seq_contains_after_push;
        if let Ok(unit) = r { assert(unit == ()); }
        assert(set_bit(prior,slot,false,r) =~= after_pass(initial,log.push((slot,r))));
    }

    proof fn project_pass<F: OpenFile,E>(owners: Seq<F>, before: DescriptorTable,
        after: DescriptorTable, calls: Calls<E>, result: Result<(),E>)
        requires enabled(owners,before,after,calls,result),
        ensures hook_effect(owners,before,after,result is Ok),
    {
        assert forall|s:u32| before.contains_key(s) && (#[trigger] after[s]) != before[s] implies captured(owners,s) by {
            let j = choose|j:int| 0 <= j < calls.len() && calls[j] == (s,Ok(()));
            assert(calls[j].0 == owners[j].slot());
        }
        if result is Ok {
            assert forall|i:int| 0 <= i < owners.len() implies marked(#[trigger] owners[i],after,false) by {
                if let Ok(unit) = calls[i].1 { assert(unit == ()); }
                assert(calls[i] == (owners[i].slot(),Ok(())));
                assert(succeeded(calls,owners[i].slot()));
            }
        }
    }
}

#[cfg(verus_keep_ghost)]
use crate::{
    native_wait::Error,
    response_stage::{FdFlags, SetFd, flags, set_descriptor},
};
#[cfg(not(verus_keep_ghost))]
use {rustix::io::FdFlags, std::io::Error};

#[cfg(not(verus_keep_ghost))]
fn set_descriptor(file: &File, bits: FdFlags) -> Result<(), Error> {
    Ok(rustix::io::fcntl_setfd(file, bits)?)
}

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    ensures enabled(files@,old(io).table(),final(io).table(),flags(final(io).history().skip(old(io).history().len() as int)),result),
        result is Ok || result matches Err(Error::Os(_)),
        hook_effect(files@,old(io).table(),final(io).table(),result is Ok),
        result is Ok ==> forall|i:int, path:Seq<u8>|
            0 <= i < files@.len() && #[trigger] super::staged::names_slot(path,files@[i].slot()) ==>
            named_description(path,final(io).table()) == Some(files@[i].description()),
        final(io).flag_frame() == old(io).flag_frame(), final(io).pid()==old(io).pid(), crate::native_commit::retains(old(io),final(io)),
))]
#[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
pub(crate) fn enable<#[cfg(verus_keep_ghost)] D: SetFd>(
    #[cfg(verus_keep_ghost)] io: &mut D,
    files: &[File],
) -> Result<(), Error> {
    let entries = files.iter();
    proof_decl! {
        let ghost initial = io.table();
        let ghost start = flags(io.history()).len() as int;
        let ghost all = files@;
        let ghost owners = entries.remaining();
    }
    proof! { assert(initial =~= after_pass(initial,flags(io.history()).skip(start))); }
    #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
        invariant iter.iter.obeys_prophetic_iter_laws(), iter.seq() == owners,
            flags(io.history()).len() == start + iter.index(), owners == all.as_ref(),
            addressed(all,flags(io.history()).skip(start),initial),
            io.table() == after_pass(initial,flags(io.history()).skip(start)),
            successes(flags(io.history()).skip(start),iter.index()),
            io.flag_frame() == old(io).flag_frame(), io.pid()==old(io).pid(),
            crate::native_commit::retains(old(io),io),
        ensures flags(io.history()).len() == start + all.len(),
    ))]
    for file in entries {
        proof_decl! { let ghost before = *io; }
        proof! { assert(*file == all[iter.index()]); }
        let reply = with_actor!(io, set_descriptor(file, FdFlags::empty()));
        proof! {
            extend(initial,before.table(),flags(before.history()).skip(start),file.slot(),reply);
            assert(flags(io.history()).skip(start) =~= flags(before.history()).skip(start).push((file.slot(),reply)));
            assert(flags(io.history()).skip(start).drop_last() =~= flags(before.history()).skip(start));
            crate::native_commit::retain(old(io),&before,io);
        }
        proof! {
            if reply is Err {
                let calls = flags(io.history()).skip(start);
                assert(calls[calls.len()-1].1 is Err);
                assert(calls =~= flags(io.history().skip(start)));
                project_pass(all,initial,io.table(),calls,reply);
            }
        }
        reply?;
    }
    proof! {
        let calls = flags(io.history()).skip(start);
        if calls.len() > 0 {
            assert(calls.last().1 is Ok);
            assert(calls.last().1->Ok_0 == ());
        }
        assert(calls =~= flags(io.history().skip(start)));
        project_pass(all,initial,io.table(),calls,Ok(()));
    }
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
pub(crate) fn callback(files: Vec<File>) -> impl Fn() -> std::io::Result<()> {
    move || enable(&files)
}

#[cfg(verus_keep_ghost)]
use crate::native_pipes::{Capture, Command, LaunchImage};

verus! {
    pub(crate) open spec fn supplied_image(before:&Command,after:&Command,borrowed:bool) -> LaunchImage {
        let image = before.image();
        if borrowed { (image.0.push(after.hooks@.last()),image.1,image.2) } else { image }
    }

    pub(crate) open spec fn lease_capture(
        lease: File, before: Seq<Capture>, after: Seq<Capture>,
    ) -> bool {
        let owners = after.last().owners();
        &&& after.len() > 0 && after.drop_last() == before && owners.len() == 1
        &&& super::staged::duplicate_of(&lease,&owners[0])
    }
}

#[cfg(kani)]
#[path = "../../proof/process/command_hook.rs"]
mod command_hook;
