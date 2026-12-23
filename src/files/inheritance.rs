//! Set close-on-exec on retained handles after exec fails, or clear it before launch.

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

    pub(super) open spec fn enable_reply<E>(calls: Calls<E>) -> Result<(),E> {
        if calls.len() == 0 { Ok(()) } else { calls.last().1 }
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
    {}

    pub(super) open spec fn flag_pass<F: OpenFile,E>(owners: Seq<F>, before: DescriptorTable,
        after: DescriptorTable, calls: Calls<E>, close: bool) -> bool {
        &&& addressed(owners,calls,before) && after == after_pass(before,calls,close)
        &&& (close || successes(calls,calls.len() as int)) ==> calls.len() == owners.len()
        &&& !close ==> successes(calls,calls.len() - 1)
    }

    pub(super) open spec fn enabled<F: OpenFile,E>(owners: Seq<F>, before: DescriptorTable,
        after: DescriptorTable, calls: Calls<E>, result: Result<(),E>) -> bool {
        flag_pass(owners,before,after,calls,false) && result == enable_reply(calls)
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
        after: DescriptorTable, calls: Calls<E>, close: bool)
        requires flag_pass(owners,before,after,calls,close),
        ensures hook_effect(owners,before,after,close,successes(calls,calls.len() as int)),
    {
        assert forall|s:u32| before.contains_key(s) && (#[trigger] after[s]) != before[s] implies captured(owners,s) by {
            let j = choose|j:int| 0 <= j < calls.len() && calls[j] == (s,Ok(()));
            assert(calls[j].0 == owners[j].slot());
        }
        if successes(calls,calls.len() as int) {
            assert forall|i:int| 0 <= i < owners.len() implies marked(#[trigger] owners[i],after,close) by {
                if let Ok(unit) = calls[i].1 { assert(unit == ()); }
                assert(calls[i] == (owners[i].slot(),Ok(())));
                assert(succeeded(calls,owners[i].slot()));
            }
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
    {}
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
    ensures flag_pass(files@,old(io).table(),final(io).table(),flags(final(io).history()).skip(flags(old(io).history()).len() as int),close),
        close ==> result is Ok,
        !close ==> enabled(files@,old(io).table(),final(io).table(),flags(final(io).history()).skip(flags(old(io).history()).len() as int),result)
            && hook_effect(files@,old(io).table(),final(io).table(),close,result is Ok),
        final(io).flag_frame() == old(io).flag_frame(), final(io).pid()==old(io).pid(), crate::native_commit::retains(old(io),final(io)),
))]
#[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
fn set_flags<#[cfg(verus_keep_ghost)] D: SetFd>(
    #[cfg(verus_keep_ghost)] io: &mut D,
    files: &[File],
    close: bool,
) -> Result<(), Error> {
    let bits = if close {
        FdFlags::CLOEXEC
    } else {
        FdFlags::empty()
    };
    let entries = files.iter();
    proof_decl! {
        let ghost initial = io.table();
        let ghost start = flags(io.history()).len() as int;
        let ghost all = files@;
        let ghost owners = entries.remaining();
    }
    proof! { assert(initial =~= after_pass(initial,flags(io.history()).skip(start),close)); }
    #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
        invariant iter.iter.obeys_prophetic_iter_laws(), iter.seq() == owners,
            flags(io.history()).len() == start + iter.index(), owners == all.as_ref(),
            addressed(all,flags(io.history()).skip(start),initial),
            io.table() == after_pass(initial,flags(io.history()).skip(start),close),
            close || successes(flags(io.history()).skip(start),iter.index()),
            io.flag_frame() == old(io).flag_frame(), io.pid()==old(io).pid(),
            crate::native_commit::retains(old(io),io),
        ensures flags(io.history()).len() == start + all.len(),
    ))]
    for file in entries {
        proof_decl! { let ghost before = *io; }
        proof! { assert(*file == all[iter.index()]); }
        let reply = with_actor!(io, set_descriptor(file, bits));
        proof! {
            extend(initial,before.table(),flags(before.history()).skip(start),file.slot(),close,reply);
            assert(flags(io.history()).skip(start) =~= flags(before.history()).skip(start).push((file.slot(),reply)));
            assert(flags(io.history()).skip(start).drop_last() =~= flags(before.history()).skip(start));
            crate::native_commit::retain(old(io),&before,io);
        }
        if !close && reply.is_err() {
            proof! {
                let calls = flags(io.history()).skip(start);
                assert(calls[calls.len()-1].1 is Err);
                project_pass(all,initial,io.table(),calls,close);
            }
            return reply;
        }
    }
    proof! {
        let calls = flags(io.history()).skip(start);
        if !close && calls.len() > 0 {
            assert(calls.last().1 is Ok);
            assert(calls.last().1->Ok_0 == ());
        }
        project_pass(all,initial,io.table(),calls,close);
    }
    Ok(())
}

// The command owns this snapshot. In a spawned child mutations to the hook
// and descriptor flags are process-local. A returning in-place exec leaves
// the armed hook in the original process until the Command is dropped.
pub(crate) struct Hook {
    files: Vec<File>,
    armed: bool,
}

verus! {
    impl Hook {
        pub(super) closed spec fn owners(&self) -> Seq<File> { self.files@ }
        pub(super) closed spec fn armed(&self) -> bool { self.armed }

        #[cfg(verus_keep_ghost)]
        pub(super) fn into_retained(self) -> (files:Vec<File>)
            ensures files@ == self.owners(),
        { self.files }
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Hook {
    #[cfg_attr(verus_keep_ghost, verus_spec(hook =>
        ensures hook.owners() == files@, !hook.armed(),
    ))]
    pub(super) fn capture(files: Vec<File>) -> Self {
        Self {
            files,
            armed: false,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
            ensures final(self).owners() == old(self).owners(), final(self).armed(),
            enabled(old(self).owners(),old(io).table(),final(io).table(),flags(final(io).history()).skip(flags(old(io).history()).len() as int),r),
            hook_effect(old(self).owners(),old(io).table(),final(io).table(),false,r is Ok),
            final(io).flag_frame() == old(io).flag_frame(), final(io).pid()==old(io).pid(),
            crate::native_commit::retains(old(io),final(io)),
            r is Ok ==> forall|i: int, path: Seq<u8>|
                0 <= i < old(self).owners().len() && #[trigger] super::staged::names_slot(path, old(self).owners()[i].slot()) ==>
                named_description(path, final(io).table()) == Some(old(self).owners()[i].description()),
    ))]
    pub(super) fn enable<#[cfg(verus_keep_ghost)] D: SetFd>(
        &mut self,
        #[cfg(verus_keep_ghost)] io: &mut D,
    ) -> Result<(), Error> {
        // Arm before the first fcntl, including the case of a partial pass.
        self.armed = true;
        with_actor!(io, set_flags(self.files.as_slice(), false))
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(ensures
        final(self).owners() == old(self).owners(), !final(self).armed(),
        final(io).flag_frame() == old(io).flag_frame(), final(io).pid()==old(io).pid(),
        crate::native_commit::retains(old(io),final(io)),
        if old(self).armed() {
            flag_pass(old(self).owners(),old(io).table(),final(io).table(),flags(final(io).history()).skip(flags(old(io).history()).len() as int),true)
        } else { *final(io) == *old(io) },
    ))]
    pub(super) fn restore<#[cfg(verus_keep_ghost)] D: SetFd>(
        &mut self,
        #[cfg(verus_keep_ghost)] io: &mut D,
    ) {
        if self.armed {
            self.armed = false;
            let _ = with_actor!(io, set_flags(self.files.as_slice(), true));
        }
    }
}

#[cfg(not(verus_keep_ghost))]
impl Hook {
    pub(crate) fn callback(mut self) -> impl FnMut() -> std::io::Result<()> {
        move || self.enable()
    }

    pub(crate) fn install(self, command: &mut std::process::Command) {
        // SAFETY: The hook owns every File. Enabling after fork only arms
        // this child's copy and uses the async-signal-safe fcntl operation.
        unsafe { crate::process::register_hook(command, self.callback()) };
    }
}

#[cfg(not(verus_keep_ghost))]
impl Drop for Hook {
    fn drop(&mut self) {
        self.restore();
    }
}

#[cfg(verus_keep_ghost)]
use crate::native_pipes::{Command, CommandHook, LaunchImage};
#[cfg(not(verus_keep_ghost))]
use std::process::Command;

verus! {
    // The unmodified registration prefix includes every caller closure
    // and the armed bit of every already installed owner.
    pub(crate) open spec fn appended(
        prior:Seq<CommandHook>, now:Seq<CommandHook>, owners:Seq<File>,
    ) -> bool {
        &&& now.len() > 0 && now.drop_last() == prior
        &&& now.last() matches CommandHook::Lease(hook) && hook.owners().len() == 1 && !hook.armed() && hook.owners() == owners
    }

    pub(crate) open spec fn supplied_image(before:&Command,after:&Command,borrowed:bool) -> LaunchImage {
        if borrowed { Command::with_lease(before.image(),after.captures().last()) } else { before.image() }
    }

    pub(crate) open spec fn lease_capture<F: OpenFile>(
        lease: F, before: Seq<Seq<F>>, after: Seq<Seq<F>>,
    ) -> bool {
        let owners = after.last();
        &&& after == before.push(owners) && owners.len() == 1
        &&& super::staged::duplicate_of(&lease,&owners[0])
    }
}

#[cfg(verus_keep_ghost)]
use crate::{
    native_pipes::native_parent::ForkTimeline,
    response_stage::{copied, slot_number},
};
use std::fs::File;

// A lease needs a private slot even when it already lives above stderr.
// The holder can release its own descriptor before the command is retired.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures final(command).invocation() == old(command).invocation(),
        final(command).rejects_input() == old(command).rejects_input(),
        final(command).stdio() == old(command).stdio(),
        final(io).pipe_history()==old(io).pipe_history(), final(io).trace()==old(io).trace(),
        match r {
            Err(error) => *final(command) == *old(command) && copied(old(io),final(io),lease,Err(error)),
            Ok(()) => lease_capture(*lease, old(command).captures(), final(command).captures())
                && final(command).image() == supplied_image(old(command),final(command),true)
                && appended(old(command).hooks@,final(command).hooks@,final(command).captures().last())
                && copied(old(io),final(io),lease,Ok(final(command).captures().last()[0])),
        },
))]
pub(crate) fn attach_lease<#[cfg(verus_keep_ghost)] K: ForkTimeline>(
    #[cfg(verus_keep_ghost)] io: &mut K,
    command: &mut Command,
    lease: &File,
) -> std::io::Result<()> {
    let copy = crate::installed_open::duplicate_file(
        lease,
        #[cfg(verus_keep_ghost)]
        io.lease_trace(),
    );
    proof! {
        slot_number(lease);
        if let Ok(file)=&copy {
            let entry=Descriptor { description:lease.description(), close_on_exec:true };
            assert(crate::response_stage::descriptor_table(io) =~=
                crate::response_stage::descriptor_table(old(io)).insert(file.slot(),entry));
        }
        assert(copied(old(io),io,lease,copy));
    }
    let copy = copy?;
    Hook::capture(vec![copy]).install(command);
    Ok(())
}

#[cfg(kani)]
#[path = "../../proof/command_hook.rs"]
mod command_hook;
