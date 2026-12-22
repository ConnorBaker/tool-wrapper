//! Relate each staged publication operation to its native Linux observations.

use crate::artifact_admission::{self as admission, Inspection};
use crate::artifact_positioned_file::{appended, flag_call};
use crate::file_identity::{Entry, StatusSource, Version};
use crate::installed_open as installed;
use crate::native_artifact::{APPEND, Error, admission_error, rejected};
use crate::native_commit::{
    Abi, Call, DescriptorKey, File, Observations, Reply, allocated, borrowed, carries_slots,
    carry_slots, current_slots, directory, finished, released, rename_call, sync_call,
    unchanged_slots,
};
use crate::native_direct_output::{
    PathIo, close_call, direct_open, entry_reply, entry_value, stat_at, stat_fd,
};
use crate::native_directory::{Physical, Slots, has_slot};
use crate::native_fcntl::Target;
use crate::native_metadata::{describes, sampled};
use crate::native_task::HOST;
use crate::publication::{
    self, Destination, Event, Lookup, Publication, PublicationPath, RenameMode, Staged,
};
use std::{
    ffi::OsStr,
    fs::File as StdFile,
    io,
    os::{fd::AsRawFd, unix::ffi::OsStrExt},
    path::Path,
};
use vstd::prelude::*;

verus! {
pub(super) type History = Seq<(Call,Reply)>;

spec fn looked_up<T>(result:Result<T,i32>) -> Lookup<T,Error> {
    match result {
        Ok(value) => Lookup::Present(value),
        Err(2) => Lookup::Missing(Error::Os(2)),
        Err(e) => Lookup::Failed(Error::Os(e)),
    }
}

fn lookup<T>(result:Result<T,i32>) -> (r:Lookup<T,Error>)
    ensures r == looked_up(result),
{
    match result {
        Ok(value) => Lookup::Present(value),
        Err(2) => Lookup::Missing(Error::Os(2)),
        Err(error) => Lookup::Failed(Error::Os(error)),
    }
}

spec fn regular(raw:Reply) -> Result<bool,i32> {
    match raw {
        Reply::Metadata(s) => Ok(s.mode & 0xf000 == 0x8000),
        Reply::Error(e) => Err(e),
        _ => arbitrary(),
    }
}

pub(super) closed spec fn initially_examined(abi:Abi,path:Seq<u8>,before:History,after:History) -> bool {
    if path.contains(0) { after == before } else {
        after == before.push((stat_at(abi,-100i32,path,256),after.last().1))
            && (after.last().1 is Metadata || after.last().1 is Error)
    }
}

pub(super) closed spec fn initial_observation(path:Seq<u8>,after:History) -> Lookup<bool,Error> {
    if path.contains(0) { Lookup::Failed(Error::Os(22)) }
    else { looked_up(regular(after.last().1)) }
}

pub(super) proof fn invalid_initial_path(path:Seq<u8>,after:History)
    requires path.contains(0u8),
    ensures initial_observation(path,after) == Lookup::Failed(Error::Os(22)),
{}

pub(super) fn initial<I:PathIo>(io:&mut I,path:&[u8]) -> (r:Lookup<bool,Error>)
    ensures initially_examined(installed::abi(),path@,old(io).history(),final(io).history()),
        r == initial_observation(path@,final(io).history()), path@.contains(0) ==> r == Lookup::Failed(Error::Os(22)),
{
    lookup(installed_files::status_installed(io,StatusSource::Path(None,path,false)).map(Entry::is_regular))
}

}

macro_rules! observe_call {
    ($io:ident, $answer:ident = $body:expr, $event:expr) => {{
        proof_decl! { let ghost previous = *$io; }
        let $answer = $body;
        proof! {
            let receipt = Receipt { end: $io.io.history().len() as int, event: $event };
            assert(observed(HOST,&$io.io,previous.io.history().len() as int,receipt)) by {
                assert($io.io.history().take(previous.io.history().len() as int) =~= previous.io.history());
                assert($io.io.history().take(receipt.end) =~= $io.io.history());
                if let Event::Edit(file,size,editor,reply) = receipt.event {
                    assert($io.io.slots_at(previous.io.history().len() as int) == current_slots(&previous.io));
                    assert(edit_observed(HOST,previous.io.history(),current_slots(&previous.io),&$io.io,key(&file),size,editor,reply));
                }
            };
            $io.receipts = Ghost(previous.receipts@.push(receipt));
            assert(slot_step(&$io.io,previous.io.history().len() as int,receipt)) by {
                reveal(slot_step);
            }
            $io.record(&previous,receipt);
        }
        $answer
    }};
}

use crate::installed_open::file_trace;

verus! {

type EditResult = Result<Result<(),Error>,Error>;
type Report<P,C> = Event<P,StdFile,C,Error>;

pub(super) open spec fn retains<I:Observations>(before:&I, after:&I, fd:i32) -> bool {
    &&& carries_slots(before,after)
    &&& has_slot(current_slots(before),fd) ==>
        forall|i:int| before.history().len() <= i <= after.history().len() ==>
            borrowed(#[trigger] after.slots_at(i),fd,current_slots(before)[fd as u32].descriptor.description)
}

pub(super) proof fn retain_loan<I:Observations>(before:&I, during:&I, after:&I, fd:i32)
    requires unchanged_slots(before,during) || retains(before,during,fd),
        unchanged_slots(during,after) || retains(during,after,fd),
        before.history().len() <= during.history().len() <= after.history().len(),
    ensures retains(before,after,fd),
{
    carry_slots(before,during,after);
    if has_slot(current_slots(before),fd) {
        let description = current_slots(before)[fd as u32].descriptor.description;
        assert(borrowed(current_slots(during),fd,description));
        assert forall|i:int| before.history().len() <= i <= after.history().len()
            implies borrowed(#[trigger] after.slots_at(i),fd,description) by {
            if i <= during.history().len() { assert(after.slots_at(i) == during.slots_at(i)); }
        }
    }
}

pub(super) open spec fn admitted<K:PathIo>(before:&K,after:&K,abi:Abi,file:File,size:u64,r:Result<u64,admission::Rejection<Error>>) -> bool {
    &&& crate::native_commit::retains(before,after) && unchanged_slots(before,after)
    &&& admission::admitted(preparation(abi,before.history(),after.history()),file,Some(size),r)
    &&& sampled(current_slots(after),after.history()[before.history().len() as int])
}

pub(super) trait Editor: Sized {
    type Io: PathIo;

    #[verifier::prophetic]
    spec fn performed(self,before:&Self::Io,after:&Self::Io,file:File,size:u64,reply:Result<(),Error>) -> bool;
    spec fn retired(self,before:&Self::Io,after:&Self::Io,file:Option<File>) -> bool;

    fn invoke(self, io:&mut Self::Io, file:&File, size:u64, checked:Ghost<(Abi,Self::Io)>) -> (r:Result<(),Error>)
        requires admitted(&checked@.1,old(io),checked@.0,*file,size,Ok(size)),
        ensures crate::native_commit::retains(old(io),final(io)),
            self.performed(old(io),final(io),*file,size,r),
            retains(old(io),final(io),file.descriptor);

    fn discard(self,io:&mut Self::Io,file:Option<&File>)
        ensures crate::native_commit::retains(old(io),final(io)),
            self.retired(old(io),final(io),match file { Some(file) => Some(*file), None => None }),
            file matches Some(file) ==> retains(old(io),final(io),file.descriptor);
}

// Keep the actor at callback entry. Its actual history and every earlier
// slot table survive the retirement of the descriptor and directory.
#[verifier::prophetic]
pub(super) open spec fn invocation<C:Editor>(archive:&C::Io,editor:C,file:File,version:Version,r:Result<(),Error>)->bool {
    exists|abi:Abi,start:History,end:C::Io,at:C::Io|
        #[trigger] edit_at(abi,start,&end,file,version.size,editor,&at,Ok(r))
        && crate::native_commit::retains(&end,archive)
        && crate::native_commit::retains(&at,archive)
        && describes(current_slots(&at),file.descriptor,version.identity)
}

pub(super) proof fn report_invocation<C:Editor>(
    abi:Abi,before:History,slots:Slots,end:&C::Io,archive:&C::Io,editor:C,file:File,version:Version,r:Result<(),Error>,
)
    requires edit_observed(abi,before,slots,end,file,version.size,editor,Ok(r)),
        crate::native_commit::retains(end,archive), describes(slots,file.descriptor,version.identity),
    ensures invocation(archive,editor,file,version,r),
{
    let at = choose|at:C::Io| #[trigger] edit_at(abi,before,end,file,version.size,editor,&at,Ok(r))
        && current_slots(&at)==slots;
    crate::native_commit::retain(&at,end,archive);
}

spec fn metadata(reply:Reply) -> Result<(bool,u64),Error> {
    match reply {
        Reply::Metadata(stat) => Ok((stat.mode & 0xf000 == 0x8000,stat.size)),
        Reply::Error(e) => Err(Error::Os(e)),
        _ => arbitrary(),
    }
}

spec fn inspection(abi:Abi, receipt:(Call,Reply)) -> admission::Observation<File,Error> {
    let (call,reply) = receipt;
    match call {
        Call::StatFd(_,descriptor) if call == stat_fd(abi,descriptor) && (reply is Metadata || reply is Error) =>
            admission::Observation::Metadata(DescriptorKey { descriptor },metadata(reply)),
        Call::StatusFlags(_,descriptor,_) if call == flag_call(abi,descriptor) && (reply is Flags || reply is Error) =>
            admission::Observation::Appends(DescriptorKey { descriptor },os_result(appended(reply))),
        _ => admission::Observation::Unrelated,
    }
}

spec fn inspection_history(abi:Abi, h:History) -> Seq<admission::Observation<File,Error>> {
    h.map_values(|receipt:(Call,Reply)| inspection(abi,receipt))
}

pub(super) closed spec fn preparation(abi:Abi, before:History, after:History) -> Seq<admission::Observation<File,Error>> {
    inspection_history(abi,after).skip(before.len() as int)
}

// Recover the native observations behind the accepted length. Only
// those replies can justify lending this descriptor to the editor.
pub(super) proof fn regular_input<I:PathIo>(abi:Abi,before:&I,after:&I,file:File,size:u64)
    requires admitted(before,after,abi,file,size,Ok(size)),
    ensures ({
        let raw = after.history();
        let i = before.history().len() as int;
        &&& raw.len()==i+2
        &&& raw[i].0==stat_fd(abi,file.descriptor)
        &&& raw[i].1 matches Reply::Metadata(s) && s.size==size && s.mode & 0xf000==0x8000
            && (has_slot(current_slots(after),file.descriptor) ==>
                describes(current_slots(after),file.descriptor,(s.dev,s.ino)))
        &&& raw.last().0==flag_call(abi,file.descriptor)
        &&& raw.last().1 matches Reply::Flags(bits) && bits & APPEND==0
    }),
{
    let raw=after.history();
    let i=before.history().len() as int;
    let log=preparation(abi,before.history(),raw);
    assert(log.len()==2);
    assert(log[0]==inspection(abi,raw[i]));
    assert(log[1]==inspection(abi,raw[i+1]));
}


impl<I:PathIo> admission::Inspection<StdFile,Error> for I {
    type Key = DescriptorKey;
    closed spec fn key(file:&StdFile) -> Self::Key { key(file) }
    closed spec fn preserved(before:&I,after:&I) -> bool {
        &&& crate::native_commit::retains(before,after) && unchanged_slots(before,after)
        &&& forall|i:int| before.history().len() <= i < after.history().len() ==>
            sampled(current_slots(before),#[trigger] after.history()[i])
    }
    proof fn preserve(before:&I,middle:&I,after:&I) {
        crate::native_commit::retain(before,middle,after);
        crate::native_commit::frame_slots(before,middle,after);
        assert forall|i:int| before.history().len() <= i < after.history().len()
            implies sampled(current_slots(before),#[trigger] after.history()[i]) by {
            if i < middle.history().len() { assert(after.history()[i] == middle.history()[i]); }
            else { assert(current_slots(before) == current_slots(middle)); }
        }
    }
    closed spec fn events(&self) -> Seq<admission::Observation<File,Error>> {
        inspection_history(HOST,self.history())
    }

    fn metadata(&mut self,file:&StdFile) -> (r:Result<(bool,u64),Error>) {
        let stat = os(installed_files::status_installed(self,StatusSource::Descriptor(file)));
        assert(self.events() =~= old(self).events().push(inspection(HOST,self.history().last())));
        match stat {
            Ok(entry) => Ok((entry.is_regular(),entry.version.len())),
            Err(e) => Err(e),
        }
    }

    fn appends(&mut self,file:&StdFile) -> (r:Result<bool,Error>) {
        let observed = installed_files::appends_installed(self,file);
        assert(self.events() =~= old(self).events().push(inspection(HOST,self.history().last())));
        observed
    }
}

#[verifier::prophetic]
pub(super) open spec fn edit_observed<C:Editor>(
    abi:Abi,before:History,slots:Slots,after:&C::Io,file:File,size:u64,editor:C,r:EditResult,
) -> bool {
    exists|at:C::Io| #[trigger] edit_at(abi,before,after,file,size,editor,&at,r)
        && current_slots(&at) == slots
}

#[verifier::prophetic]
pub(super) open spec fn edit_at<C:Editor>(
    abi:Abi,before:History,after:&C::Io,file:File,size:u64,editor:C,at:&C::Io,r:EditResult,
) -> bool {
    &&& before.is_prefix_of(at.history()) && crate::native_commit::retains(at,after)
    &&& match r {
        Err(error) => editor.retired(at,after,Some(file)) && exists|cause:admission::Rejection<Error>|
            #[trigger] admission::admitted(preparation(abi,before,at.history()),file,Some(size),Err(cause))
                && rejected(cause) == error,
        Ok(reply) => admission::admitted(preparation(abi,before,at.history()),file,Some(size),Ok(size))
            && editor.performed(at,after,file,size,reply),
    }
}

impl<I:PathIo,C:Editor<Io=I>> admission::Editing<File,C,Result<(),Error>> for I {
    type Witness = Ghost<(Abi,I)>;

    closed spec fn ready(&self,file:&File,size:u64,checked:Self::Witness) -> bool {
        admitted(&checked@.1,self,checked@.0,*file,size,Ok(size))
    }

    #[verifier::prophetic]
    closed spec fn completed(&self,after:&Self,file:&File,editor:C,invocation:Option<(u64,Result<(),Error>)>) -> bool {
        &&& crate::native_commit::retains(self,after)
        &&& retains(self,after,file.descriptor)
        &&& match invocation {
            Some((size,reply)) => editor.performed(self,after,*file,size,reply),
            None => editor.retired(self,after,Some(*file)),
        }
    }

    fn invoke(&mut self,file:&File,size:u64,editor:C,checked:Self::Witness) -> Result<(),Error> {
        editor.invoke(self,file,size,checked)
    }

    fn discard(&mut self,file:&File,editor:C) {
        editor.discard(self,Some(file));
    }
}

pub(super) fn checked_edit<I:PathIo,C:Editor<Io=I>>(
    io:&mut I, abi:Abi, file:&StdFile, expected:u64, editor:C,
) -> (r:EditResult)
    requires abi == installed::abi(),
    ensures crate::native_commit::retains(old(io),final(io)),
        edit_observed(abi,old(io).history(),current_slots(old(io)),final(io),key(file),expected,editor,r),
        retains(old(io),final(io),installed::slot(file)),
{
    let ghost baseline = *io;
    let verified = Ghost((abi,baseline));
    let observed = admission::admit(io,file,Some(expected));
    let ghost prepared = *io;
    let ghost outcome = observed;
    let reply = admission::complete_edit(io,&descriptor(file),observed,editor,verified);
    let result = match reply { Ok(value) => Ok(value), Err(cause) => Err(admission_error(cause)) };
    proof {
        retain_loan(&baseline,&prepared,io,installed::slot(file));
        assert(admitted(&baseline,&prepared,abi,key(file),expected,outcome));
        assert(outcome is Ok ==> outcome==Ok(expected));
        assert(edit_at(abi,baseline.history(),io,key(file),expected,editor,&prepared,result));
    }
    result
}

pub(super) open spec fn os_result<T>(r:Result<T,i32>) -> Result<T,Error> {
    match r { Ok(value) => Ok(value), Err(e) => Err(Error::Os(e)) }
}

pub(super) fn os<T>(r:Result<T,i32>) -> (out:Result<T,Error>)
    ensures out == os_result(r),
{
    match r { Ok(value) => Ok(value), Err(e) => Err(Error::Os(e)) }
}

pub(super) open spec fn key(file:&StdFile) -> DescriptorKey {
    DescriptorKey { descriptor:installed::slot(file) }
}

pub(super) fn descriptor(file:&StdFile) -> (r:DescriptorKey)
    ensures r == key(file)
{
    DescriptorKey { descriptor: file.as_raw_fd() }
}

pub(crate) open spec fn opened_file(reply:Reply,answer:Result<StdFile,Error>) -> bool {
    match (reply,answer) {
        (Reply::Opened(fd),Ok(file)) => fd == installed::slot(&file),
        (Reply::Error(e),Err(Error::Os(code))) => e == code,
        _ => false,
    }
}

spec fn entry(reply:Reply) -> Result<Entry,i32> {
    match reply {
        Reply::Metadata(stat) => Ok(entry_value(stat)),
        Reply::Error(e) => Err(e),
        _ => arbitrary(),
    }
}

spec fn unit(reply:Reply) -> Result<(),i32> {
    match reply {
        Reply::Done => Ok(()),
        Reply::Error(e) => Err(e),
        _ => arbitrary(),
    }
}

// A cut stores only the type marker and information erased by the syscall ABI.
// The driver event carries the publication result and its operands. Its cut
// locates the Linux evidence, including retries and the edit's caller effects.
struct Receipt<P,C:Editor> {
    end: int,
    event: Report<P,C>,
}

spec fn receipt_events<P,C:Editor>(receipts:Seq<Receipt<P,C>>) -> Seq<Report<P,C>> {
    receipts.map_values(|receipt:Receipt<P,C>| receipt.event)
}

spec fn invalid<P:PublicationPath,C>(event:Report<P,C>) -> bool {
    match event {
        Event::Open(path,r) => path.bytes().contains(0u8) && r == Err(Error::Os(22)),
        Event::Lookup(path,r) => path.bytes().contains(0u8) && r == Lookup::Failed(Error::Os(22)),
        Event::Parent(path,r) => path.contains(0u8) && r == Err(Error::Os(22)),
        Event::Destination(_,name,r) => name.contains(0u8) && r == Lookup::Failed(Error::Os(22)),
        _ => false,
    }
}

#[verifier::prophetic]
spec fn observed<P:PublicationPath,C:Editor>(
    abi:Abi, archive:&C::Io, from:int, receipt:Receipt<P,C>,
) -> bool {
    let before = archive.history().take(from);
    let after = archive.history().take(receipt.end);
    let (_,reply) = after.last();
    &&& before.is_prefix_of(after)
    &&& if let Event::Edit(file,size,editor,r) = receipt.event {
        exists|end:C::Io| end.history()==after && crate::native_commit::retains(&end,archive)
            && #[trigger] edit_observed(abi,before,archive.slots_at(from),&end,key(&file),size,editor,r)
    } else if let Event::Rename(path,file,name,exclusive,r) = receipt.event {
        exists|raw:Result<(),i32>| #[trigger] os_result(raw) == r
            && installed::changed_entry(abi,path.bytes(),Some((installed::slot(&file),name,exclusive)),before,after,raw)
    } else if before == after {
        invalid(receipt.event)
    } else {
        match receipt.event {
            Event::Open(path,r) => !path.bytes().contains(0u8)
                && finished(direct_open(abi,path.bytes()),before,after,reply)
                && opened_file(reply,r),
            Event::Stat(file,r) => after == before.push((stat_fd(abi,installed::slot(&file)),reply))
                && (reply is Metadata || reply is Error) && r == os_result(entry(reply)),
            Event::Sync(file,r) => finished(sync_call(abi,installed::slot(&file)),before,after,reply)
                && (reply is Done || reply is Error) && r == os_result(unit(reply)),
            Event::Lookup(path,r) => !path.bytes().contains(0u8)
                && after == before.push((stat_at(abi,-100i32,path.bytes(),256),reply))
                && (reply is Metadata || reply is Error) && r == looked_up(entry(reply)),
            Event::Parent(path,r) => !path.contains(0u8)
                && finished(directory(abi,path),before,after,reply)
                && opened_file(reply,r),
            Event::Destination(file,name,r) => !name.contains(0u8)
                && after == before.push((stat_at(abi,installed::slot(&file),name,256),reply))
                && (reply is Metadata || reply is Error) && r == looked_up(regular(reply)),
            Event::Edit(..) | Event::Rename(..) => false,
        }
    }
}

spec fn cursor<P,C:Editor>(begin:int,receipts:Seq<Receipt<P,C>>, index:int) -> int {
    if index == 0 { begin } else { receipts[index-1].end }
}

pub(crate) mod installed_files {
    use super::*;
    use crate::{direct, installed_open as native, std_path::spelling};

    pub(crate) open spec fn trace_agrees<K:Observations>(actor:&K,state:native::State) -> bool {
        &&& native::well_formed(state)
        &&& state.0 == actor.history()
        &&& forall|i:int| 0 <= i < state.1.len() ==> state.1[i] == #[trigger] actor.slots_at(i)
    }

    pub(crate) proof fn follows<K:Observations>(before:&K,after:&K,first:native::State,last:native::State)
        requires trace_agrees(before,first), trace_agrees(after,last), native::preserves(first,last)
        ensures crate::native_commit::retains(before,after),
            first.1.last()==current_slots(before), last.1.last()==current_slots(after),
    {
        assert forall|i:int| 0 <= i <= before.history().len()
            implies #[trigger] after.slots_at(i) == before.slots_at(i) by {
            assert(first.1[i] == last.1[i]);
        }
    }

    // Failed attempts and interruptions cannot allocate a slot. Only
    // the last reply can change the descriptor map.
    pub(crate) proof fn allocating<K:Observations>(before:&K,after:&K,first:native::State,last:native::State)
        requires trace_agrees(before,first), trace_agrees(after,last), native::preserves(first,last),
            forall|i:int| first.0.len() <= i < last.0.len() ==> #[trigger] last.1[i]==first.1.last(),
        ensures crate::native_commit::retains(before,after),
            first.1.last()==current_slots(before), last.1.last()==current_slots(after),
            forall|i:int| before.history().len() <= i < after.history().len() ==>
                #[trigger] after.slots_at(i)==current_slots(before),
    {
        follows(before,after,first,last);
        assert forall|i:int| before.history().len() <= i < after.history().len()
            implies #[trigger] after.slots_at(i)==current_slots(before) by {
            assert(last.1[i]==first.1.last());
        }
    }

    pub(crate) proof fn stable<K:Observations>(before:&K,after:&K,first:native::State,last:native::State)
        requires trace_agrees(before,first), trace_agrees(after,last), native::stable_slots(first,last)
        ensures unchanged_slots(before,after)
    {
        follows(before,after,first,last);
        assert forall|i:int| before.history().len() <= i <= after.history().len()
            implies #[trigger] after.slots_at(i) == current_slots(before) by {
            assert(last.1[i] == first.1.last());
        }
    }

    pub(crate) fn sync_installed<K:PathIo>(actor:&mut K,file:&StdFile) -> (r:io::Result<()>)
        ensures r matches Err(error) ==> crate::std_wait::io_errno(&error) is Some,
            unchanged_slots(old(actor),final(actor)),
            finished(sync_call(native::abi(),native::slot(file)),old(actor).history(),final(actor).history(),
                crate::native_commit::unit_reply(native::convert(r)))
    {
        file_trace!(actor,stable,native::sync_file,file)
    }

    pub(super) fn appends_installed<K:PathIo>(actor:&mut K,file:&StdFile) -> (r:Result<bool,Error>)
        ensures unchanged_slots(old(actor),final(actor)),
            final(actor).history().last().1 is Flags || final(actor).history().last().1 is Error,
            final(actor).history() == old(actor).history().push((flag_call(native::abi(),native::slot(file)),final(actor).history().last().1)),
            r == os_result(appended(final(actor).history().last().1)),
    {
        project(file_trace!(actor,stable,crate::artifact_positioned_file::appends,file))
    }

    pub(crate) fn open_installed<K:PathIo>(actor:&mut K,bytes:&[u8],flags:rustix::fs::OFlags) -> (r:Result<StdFile,Error>)
        requires native::close_on_exec(flags),
        ensures crate::native_commit::retains(old(actor),final(actor)),
            bytes@.contains(0u8) ==> r == Err(Error::Os(22)) && unchanged_slots(old(actor),final(actor))
                && old(actor).history() == final(actor).history(),
            !bytes@.contains(0u8) ==> {
                let request = native::request(flags,bytes@);
                let reply = final(actor).history().last().1;
                &&& finished(request,old(actor).history(),final(actor).history(),reply)
                &&& opened_file(reply,r)
                &&& crate::native_commit::opening(old(actor),final(actor),request,reply)
            },
            r matches Ok(file) ==> borrowed(current_slots(final(actor)),native::slot(&file),native::description(&file))
    {
        let word = OsStr::from_bytes(bytes);
        proof { crate::std_os_str::borrowed_argument(word); }
        project(file_trace!(actor,allocating,native::open_file,Path::new(word),flags))
    }

    pub(crate) fn open_generated<I:PathIo>(io:&mut I,target:Target,path:&[u8]) -> (r:Result<(StdFile,Entry),Error>)
        requires target.abi() == native::abi(),
        ensures crate::native_direct_output::opened(target.abi(),path@,old(io),final(io),r),
            crate::native_commit::retains(old(io),final(io)),
    {
        let word = OsStr::from_bytes(path);
        proof { crate::std_os_str::borrowed_argument(word); }
        project(file_trace!(io,follows,native::open_generated,Path::new(word)))
    }

    pub(crate) fn status_installed<K:PathIo>(actor:&mut K,source:StatusSource<'_>) -> (r:Result<Entry,i32>)
        ensures unchanged_slots(old(actor),final(actor)),
            source.recorded(current_slots(old(actor)),old(actor).history(),final(actor).history(),r),
    {
        raw(file_trace!(actor,stable,crate::file_identity::status,source))
    }

    pub(super) fn rename_installed<K:PathIo>(actor:&mut K,path:&[u8],parent:&StdFile,name:&[u8],exclusive:bool)
        -> (r:Result<(),i32>)
        ensures unchanged_slots(old(actor),final(actor)),
            native::changed_entry(native::abi(),path@,Some((native::slot(parent),name@,exclusive)),old(actor).history(),final(actor).history(),r),
    {
        raw(file_trace!(actor,stable,native::rename_file,path,parent,name,exclusive))
    }

    pub(crate) fn unlink_installed<K:PathIo>(actor:&mut K,path:&[u8]) -> (r:Result<(),i32>)
        ensures unchanged_slots(old(actor),final(actor)),
            native::changed_entry(native::abi(),path@,None,old(actor).history(),final(actor).history(),r),
    {
        raw(file_trace!(actor,stable,native::unlink_file,path))
    }

    fn raw<T>(r: io::Result<T>) -> (answer:Result<T,i32>)
        requires r matches Err(error) ==> crate::std_wait::io_errno(&error) is Some,
        ensures answer == native::convert(r)
    {
        match r { Ok(value) => Ok(value), Err(error) => Err(error.raw_os_error().unwrap()) }
    }

    pub(crate) fn project<T>(r: io::Result<T>) -> (answer:Result<T,Error>)
        requires r matches Err(error) ==> crate::std_wait::io_errno(&error) is Some,
        ensures answer == os_result(native::convert(r))
    {
        os(raw(r))
    }

    pub(crate) fn close_installed<I:PathIo>(io:&mut I,target:Target,file:StdFile) -> (r:Result<(),Error>)
        requires target.abi() == native::abi(),
        ensures crate::native_commit::retains(old(io),final(io)), crate::native_direct_output::closed(old(io),final(io),target,native::slot(&file),r),
    {
        project(file_trace!(io,follows,native::close_output,file,verus_exec_expr!(Ghost(target))))
    }

    pub(crate) fn retire_installed<K:PathIo>(actor:&mut K,file:StdFile)
        ensures crate::native_commit::retains(old(actor),final(actor)),
            final(actor).history() == old(actor).history().push((close_call(native::abi(),native::slot(&file)),final(actor).history().last().1)),
            released(current_slots(old(actor)),current_slots(final(actor)),native::slot(&file),final(actor).history().last().1),
            final(actor).history().last().1 == Reply::Done || (final(actor).history().last().1 matches Reply::Error(code) && 1<=code<=4095)
    {
        file_trace!(actor,follows,native::retire_file,file)
    }

}

#[verifier::opaque]
spec fn slot_step<I:Observations,P,C:Editor>(io:&I, from:int, receipt:Receipt<P,C>) -> bool {
    let to = receipt.end;
    let first = io.slots_at(from);
    &&& receipt.event is Stat ==> from < to && sampled(first,io.history()[to-1])
    &&& if from < to && (receipt.event is Open || receipt.event is Parent) {
        let (call,reply) = io.history()[to-1];
        &&& allocated(first,io.slots_at(to),call,reply)
        &&& (match receipt.event {
            Event::Open(_,Ok(file)) | Event::Parent(_,Ok(file)) =>
                borrowed(io.slots_at(to),installed::slot(&file),installed::description(&file)),
            _ => true,
        })
        &&& forall|i:int| from <= i < to ==> #[trigger] io.slots_at(i) == first
    } else if let Event::Edit(file,..) = receipt.event {
        &&& has_slot(first,installed::slot(&file)) ==>
            forall|i:int| from <= i <= to ==> borrowed(#[trigger] io.slots_at(i),
                installed::slot(&file),first[installed::slot(&file) as u32].descriptor.description)
    } else {
        forall|i:int| from <= i <= to ==> #[trigger] io.slots_at(i) == first
    }
}

#[verifier::prophetic]
spec fn evidenced<I:PathIo,P:PublicationPath,C:Editor<Io=I>>(io:&I,abi:Abi,from:int,receipt:Receipt<P,C>) -> bool {
    observed(abi,io,from,receipt)
        && slot_step(io,from,receipt)
}

#[verifier::prophetic]
spec fn journal<I:PathIo,P:PublicationPath,C:Editor<Io=I>>(io:&I,abi:Abi,start:int,receipts:Seq<Receipt<P,C>>) -> bool {
    let end = cursor(start,receipts,receipts.len() as int);
    &&& 0 <= start <= end <= io.history().len()
    &&& forall|i:int| 0 <= i < receipts.len() ==> {
        let receipt = #[trigger] receipts[i];
        let from = cursor(start,receipts,i);
        &&& start <= from <= receipt.end <= end
        &&& evidenced(io,abi,from,receipt)
    }
}

proof fn carry_receipt<I:PathIo,P:PublicationPath,C:Editor<Io=I>>(old:&I,new:&I,abi:Abi,from:int,receipt:Receipt<P,C>)
    requires 0 <= from <= receipt.end <= old.history().len(),
        crate::native_commit::retains(old,new), evidenced(old,abi,from,receipt),
    ensures evidenced(new,abi,from,receipt),
{
    reveal(slot_step);
    let to = receipt.end;
    assert(old.history().take(from) =~= new.history().take(from));
    assert(old.history().take(to) =~= new.history().take(to));
    assert(old.slots_at(from) == new.slots_at(from));
    if let Event::Edit(file,size,editor,r) = receipt.event {
        let end = choose|end:I| end.history()==old.history().take(to)
            && crate::native_commit::retains(&end,old)
            && #[trigger] edit_observed(abi,old.history().take(from),old.slots_at(from),&end,key(&file),size,editor,r);
        crate::native_commit::retain(&end,old,new);
    } else if from < to && (receipt.event is Open || receipt.event is Parent || receipt.event is Stat) {
        assert(old.history()[to-1] == new.history()[to-1]);
    }
}

proof fn keeps_original<I:Observations,P,C:Editor>(
    io:&I, from:int, receipt:Receipt<P,C>, fd:i32, description:int, cut:int,
)
    requires slot_step(io,from,receipt), from <= cut <= receipt.end,
        borrowed(io.slots_at(from),fd,description),
        receipt.event matches Event::Edit(file,..) ==> installed::slot(&file) == fd,
    ensures borrowed(io.slots_at(cut),fd,description),
{
    reveal(slot_step);
    let to = receipt.end;
    if cut == to && from < to && (receipt.event is Parent || receipt.event is Open) {
        if let Reply::Opened(other) = io.history()[to-1].1 {
            assert(other >= 0 && fd >= 0 && other as u32 != fd as u32);
        }
    }
}

proof fn advance_receipts<I:PathIo,P:PublicationPath,C:Editor<Io=I>>(old:&I,new:&I,abi:Abi,start:int,prior:Seq<Receipt<P,C>>,added:Option<Receipt<P,C>>)
    requires journal(old,abi,start,prior), crate::native_commit::retains(old,new),
        added matches Some(r) ==> cursor(start,prior,prior.len() as int) == old.history().len()
            && r.end == new.history().len() && evidenced(new,abi,old.history().len() as int,r),
    ensures journal(new,abi,start,match added { Some(r) => prior.push(r), None => prior }),
{
    let next = match added { Some(r) => prior.push(r), None => prior };
    assert forall|i:int| 0 <= i < next.len() implies {
        let receipt = #[trigger] next[i];
        let from = cursor(start,next,i);
        &&& start <= from <= receipt.end <= cursor(start,next,next.len() as int)
        &&& evidenced(new,abi,from,receipt)
    } by {
        if i < prior.len() {
            assert(next[i] == prior[i] && cursor(start,next,i) == cursor(start,prior,i));
            carry_receipt(old,new,abi,cursor(start,prior,i),prior[i]);
        } else {
            assert(cursor(start,next,i) == old.history().len());
        }
    }
}

spec fn close_from<I:Observations>(io:&I,abi:Abi,cut:int) -> bool {
    forall|i:int| cut <= i < io.history().len() ==> {
        let (call,reply) = #[trigger] io.history()[i];
        let fd = call->Close_1;
        call == close_call(abi,fd) && released(io.slots_at(i),io.slots_at(i+1),fd,reply)
    }
}

#[verifier::reject_recursive_types(I)]
#[verifier::reject_recursive_types(P)]
#[verifier::reject_recursive_types(C)]
pub(super) struct Native<I:PathIo,P:PublicationPath,C:Editor<Io=I>> {
    io: I,
    target: Target,
    sealed: Ghost<bool>,
    start: Ghost<I>,
    receipts: Ghost<Seq<Receipt<P,C>>>,
}

impl<I:PathIo,P:PublicationPath,C:Editor<Io=I>> Native<I,P,C> {
    spec fn begin(&self) -> int { self.start@.history().len() as int }

    spec fn end(&self) -> int { cursor(self.begin(),self.receipts@,self.receipts@.len() as int) }

    spec fn start_retained(&self) -> bool { crate::native_commit::retains(&self.start@,&self.io) }

    #[verifier::prophetic]
    pub(super) closed spec fn native_receipts(&self) -> bool {
        journal(&self.io,HOST,self.begin(),self.receipts@)
    }

    pub(super) closed spec fn retirement_cut(&self) -> int {
        self.io.history().len() as int
    }

    #[verifier::prophetic]
    spec fn body_recorded(&self) -> bool {
        self.native_receipts() && self.start_retained() && self.target.abi() == HOST
    }

    #[verifier::prophetic]
    spec fn returned_calls(&self) -> bool {
        self.body_recorded() && self.end() <= self.io.history().len()
            && close_from(&self.io,HOST,self.end())
    }

    pub(super) proof fn prove_native_receipts(&self)
        requires self.retired(),
        ensures self.native_receipts(),
    {}

    spec fn prefix(&self, i:int) -> History {
        self.io.history().take(cursor(self.begin(),self.receipts@,i))
    }

    spec fn last(&self, i:int) -> (Call,Reply) { self.prefix(i+1).last() }

    pub(super) closed spec fn native_commit(&self, staged:P, dest:Destination, mode:RenameMode) -> bool {
        let log = self.events();
        let (path,name) = dest;
        log.len() >= 7 ==> (log[5] matches Event::Parent(_,Ok(file)) && {
                let fd = installed::slot(&file);
                &&& self.last(5) == (directory(HOST,path),Reply::Opened(fd))
                &&& !staged.bytes().contains(0u8) && !path.contains(0u8) && !name.contains(0u8)
                &&& self.prefix(7) == self.prefix(6).push((stat_at(HOST,fd,name,256),self.last(6).1))
                &&& log.len() >= 8 ==> self.prefix(8) == self.prefix(7).push((
                    rename_call(HOST,-100i32,staged.bytes(),fd,name,if mode is Create { Some(1) } else { None }),
                    self.last(7).1))
                &&& log.len() == 9 ==> finished(sync_call(HOST,fd),self.prefix(8),self.prefix(9),self.last(8).1)
            })
    }

    #[verifier::rlimit(30)]
    proof fn observed_at(&self, i:int)
        requires self.native_receipts(), 0 <= i < self.receipts@.len(),
        ensures observed::<P,C>(HOST,&self.io,cursor(self.begin(),self.receipts@,i),self.receipts@[i]),
            slot_step(&self.io,cursor(self.begin(),self.receipts@,i),self.receipts@[i]),
            self.events()[i] == self.receipts@[i].event,
            self.begin() <= cursor(self.begin(),self.receipts@,i) <= self.receipts@[i].end <= self.end(),
    {}

    pub(super) proof fn editor_at(&self,archive:&I)
        requires self.retired(), crate::native_commit::retains(&self.actor(),archive),
            publication::owner_operands(self.events()), self.events().len()>2,
        ensures self.events()[2] matches Event::Edit(file,size,editor,Ok(r)) ==>
            self.events()[1] matches Event::Stat(f,Ok(entry)) ==> f==file && entry.version.size==size ==>
                invocation(archive,editor,key(&file),entry.version,r),
    {
        self.observed_at(1);
        self.observed_at(2);
        if let (Event::Stat(f,Ok(entry)),Event::Edit(file,size,editor,Ok(r))) = (self.events()[1],self.events()[2]) {
            if f!=file || entry.version.size!=size { return; }
            let from = cursor(self.begin(),self.receipts@,2);
            let prior = cursor(self.begin(),self.receipts@,1);
            assert(self.io.history()[from-1]==self.last(1));
            let end = choose|end:C::Io| end.history()==self.prefix(3)
                && crate::native_commit::retains(&end,&self.io)
                && #[trigger] edit_observed(HOST,self.prefix(2),self.io.slots_at(from),&end,key(&file),size,editor,Ok(r));
            reveal(slot_step);
            assert(self.acquired(0) == Some(file));
            self.live_at(0,1,file,from);
            assert(has_slot(self.io.slots_at(from),installed::slot(&file)));
            crate::native_commit::retain(&end,&self.actor(),archive);
            report_invocation(HOST,self.prefix(2),self.io.slots_at(from),&end,archive,editor,key(&file),entry.version,r);
        }
    }

    pub(super) proof fn prove_native_commit(&self, stage:&Staged<P>, mode:RenameMode)
        requires stage.valid(), self.native_receipts(), publication::owner_operands(self.events()),
            publication::commit_coordinates(self.events(),*stage.path_value(),stage.destination(),mode),
        ensures self.native_commit(*stage.path_value(),stage.destination(),mode),
    {
        let log = self.events();
        if log.len() >= 7 {
            self.observed_at(0);
            self.observed_at(5);
            self.observed_at(6);
            assert(log[1] is Stat);
            assert(log[0] matches Event::Open(path,Ok(_)) && path == *stage.path_value());
            stage.admitted_coordinates();
            if log.len() >= 8 { self.observed_at(7); }
            if log.len() == 9 { self.observed_at(8); }
        }
    }

    spec fn acquired(&self, opening:int) -> Option<StdFile> {
        match self.events()[opening] {
            Event::Open(_,Ok(file)) | Event::Parent(_,Ok(file)) => Some(file),
            _ => None,
        }
    }

    spec fn live(&self, file:StdFile, opening:int, end:int) -> bool {
        let born = self.receipts@[opening].end;
        &&& 0 <= opening < self.receipts@.len()
        &&& born <= end
        &&& forall|i:int| born <= i <= end ==>
            borrowed(#[trigger] self.io.slots_at(i),installed::slot(&file),installed::description(&file))
    }

    #[verifier::spinoff_prover]
    #[verifier::rlimit(50)]
    proof fn opened_at(&self, i:int, file:StdFile)
        requires self.native_receipts(), 0 <= i < self.events().len(), self.acquired(i) == Some(file),
        ensures ({
            let from = cursor(self.begin(),self.receipts@,i);
            let to = self.receipts@[i].end;
            let fd = installed::slot(&file);
            &&& allocated(self.io.slots_at(from),self.io.slots_at(to),self.last(i).0,Reply::Opened(fd))
            &&& borrowed(self.io.slots_at(to),fd,installed::description(&file))
        }),
    {
        self.observed_at(i);
        let from = cursor(self.begin(),self.receipts@,i);
        let to = self.receipts@[i].end;
        assert(from < to) by {
            if from == to { assert(self.prefix(i) == self.prefix(i+1)); }
        }
        assert(self.last(i) == self.io.history()[to-1]) by {
            assert(self.prefix(i+1).len() == to);
        }
        assert(self.last(i).1 == Reply::Opened(installed::slot(&file)));
        reveal(slot_step);
    }

    // An acquisition establishes identity at its closing cut. Each subsequent
    // receipt preserves that owner across all its cuts, including editor calls.
    #[verifier::spinoff_prover]
    proof fn live_at(&self, opening:int, through:int, file:StdFile, cut:int)
        requires self.native_receipts(), publication::owner_operands(self.events()),
            0 <= opening <= through < self.events().len(), opening == 0 || opening == 5,
            self.acquired(opening) == Some(file),
        ensures self.receipts@[opening].end <= self.receipts@[through].end,
            self.receipts@[opening].end <= cut <= self.receipts@[through].end ==>
                borrowed(self.io.slots_at(cut),installed::slot(&file),installed::description(&file)),
        decreases through - opening,
    {
        hide(observed);
        if opening == through {
            self.opened_at(opening,file);
        } else {
            let from = cursor(self.begin(),self.receipts@,through);
            let receipt = self.receipts@[through];
            self.live_at(opening,through-1,file,if cut <= from { cut } else { from });
            self.observed_at(through);
            if from < cut <= receipt.end {
                if let Event::Edit(edited,..) = receipt.event {
                    assert(through == 2 && opening == 0 && edited == file);
                }
                keeps_original(&self.io,from,receipt,installed::slot(&file),installed::description(&file),cut);
            }
        }
    }

    proof fn lives_through(&self, opening:int, through:int, file:StdFile)
        requires self.native_receipts(), publication::owner_operands(self.events()),
            0 <= opening <= through < self.events().len(), opening == 0 || opening == 5,
            self.acquired(opening) == Some(file),
        ensures self.live(file,opening,self.receipts@[through].end),
    {
        let born = self.receipts@[opening].end;
        self.live_at(opening,through,file,born);
        assert forall|cut:int| born <= cut <= self.receipts@[through].end implies borrowed(
            #[trigger] self.io.slots_at(cut),installed::slot(&file),installed::description(&file)) by {
            self.live_at(opening,through,file,cut);
        }
    }

    #[verifier::prophetic]
    pub(super) closed spec fn publication_descriptors(&self) -> bool {
        let log = self.events();
        let slots_at_return = self.io.slots_at(self.retirement_cut());
        &&& self.retired() && self.releases() == publication::released(log).map_values(|owner:StdFile| Self::owner_key(&owner))
        &&& (log.len() > 0 ==> (log[0] matches Event::Open(_,Ok(file)) ==>
            self.live(file,0,self.end()) && !has_slot(slots_at_return,installed::slot(&file))))
        &&& (log.len() > 5 ==> (log[5] matches Event::Parent(_,Ok(dir)) ==>
            self.live(dir,5,self.end()) && !has_slot(slots_at_return,installed::slot(&dir))
                && (log[0] matches Event::Open(_,Ok(file)) && installed::slot(&file) != installed::slot(&dir)
                    && installed::description(&file) != installed::description(&dir))))
    }

    proof fn observed_release(&self, file:StdFile, index:int)
        requires self.retired(), 0 <= index < self.releases().len(), self.releases()[index] == installed::slot(&file),
        ensures ({
            let raw = &self.io;
            let at = self.end()+index;
            released(raw.slots_at(at),raw.slots_at(at+1),installed::slot(&file),raw.history()[at].1)
        }),
    {
        let suffix = self.io.history().skip(self.end());
        assert(suffix[index] == self.io.history()[self.end()+index]);
    }

    #[verifier::spinoff_prover]
    pub(super) proof fn prove_publication_descriptors(&self)
        requires self.retired(), publication::owner_operands(self.events()),
            self.releases() == publication::released(self.events()).map_values(|owner:StdFile| Self::owner_key(&owner)),
        ensures self.publication_descriptors(),
    {
        hide(evidenced);
        let log = self.events();
        let raw = &self.io;
        let last = self.retirement_cut();
        let end = self.end();
        assert(last == end+self.releases().len());
        if log.len() > 5 {
            assert(log[1] is Stat);
            assert(log[0] matches Event::Open(_,Ok(_)));
        }
        if let (true,Event::Open(_,Ok(file))) = (log.len() > 0,log[0]) {
            let fd = installed::slot(&file);
            let desc = installed::description(&file);
            let final_receipt = log.len() as int - 1;
            self.lives_through(0,final_receipt,file);
            match (log.len() > 5,log[5]) {
                (true,Event::Parent(_,Ok(dir))) => {
                    self.lives_through(5,final_receipt,dir);
                    let from = cursor(self.begin(),self.receipts@,5);
                    let to = self.receipts@[5].end;
                    self.live_at(0,4,file,from);
                    self.opened_at(5,dir);
                    crate::native_commit::new_open_is_distinct(raw.slots_at(from),raw.slots_at(to),
                        self.last(5).0,installed::slot(&dir),fd,desc);
                    assert(self.releases() =~= seq![installed::slot(&dir),fd]);
                    self.observed_release(dir,0);
                    assert(borrowed(raw.slots_at(end+1),fd,desc));
                    self.observed_release(file,1);
                    assert(!has_slot(raw.slots_at(last),installed::slot(&dir)));
                },
                _ => {
                    assert(self.releases() =~= seq![fd]);
                    self.observed_release(file,0);
                },
            }
            assert(!has_slot(raw.slots_at(last),fd));
        }
    }

    pub(super) closed spec fn start_scope(actor:&I,target:Target) -> (Target,I) {
        (target,*actor)
    }

    pub(super) proof fn retains_start(&self,actor:&I,target:Target)
        requires self.retired(), self.scope() == Self::start_scope(actor,target),
        ensures crate::native_commit::retains(actor,&self.actor()),
    {}

    // Each receipt relates the driver event to its Linux calls and slots.
    proof fn record(&self,before:&Self,receipt:Receipt<P,C>)
        requires before.active(), self.target == before.target,
            self.start == before.start, self.sealed == before.sealed,
            self.receipts@ == before.receipts@.push(receipt), receipt.end == self.io.history().len(),
            observed(HOST,&self.io,before.io.history().len() as int,receipt),
            crate::native_commit::retains(&before.io,&self.io),
            slot_step(&self.io,before.io.history().len() as int,receipt),
        ensures self.active(), self.scope() == before.scope(),
            self.events() == before.events().push(receipt.event), self.releases().len() == 0,
    {
        let (old,new) = (&before.io,&self.io);
        assert(new.history().take(old.history().len() as int) =~= old.history());
        assert(new.history().take(receipt.end) =~= new.history());
        advance_receipts(old,new,HOST,self.begin(),before.receipts@,Some(receipt));
        crate::native_commit::retain(&self.start@,old,new);
        let event = receipt.event;
        assert(self.events() =~= before.events().push(event));
    }

    #[verifier::prophetic]
    pub(super) closed spec fn archived_on(&self,actor:&I) -> bool {
        self.publication_descriptors() && crate::native_commit::retains(&self.actor(),actor)
    }

    pub(super) proof fn archive(&self,actor:&I)
        requires self.publication_descriptors(), crate::native_commit::retains(&self.actor(),actor),
        ensures self.archived_on(actor),
    {}

    pub(super) closed spec fn actor(&self) -> I { self.io }

    pub(super) closed spec fn slot_at_retirement(&self) -> Slots {
        self.io.slots_at(self.retirement_cut())
    }

    pub(super) proof fn retirement_slots(&self) where I:Physical
        requires self.retired(),
        ensures self.slot_at_retirement() == self.actor().slots(),
    {
        self.io.slots_at_current_cut();
    }

    pub(super) closed spec fn libc_target(&self) -> Target { self.target }

    pub(super) proof fn scope_target(&self)
        ensures self.scope().0 == self.libc_target(),
    {}

    pub(super) fn into_actor(self) -> (r:(I,Target))
        ensures r == (self.actor(),self.libc_target()),
    { (self.io,self.target) }

    pub(super) fn new(io:I, target:Target) -> (r:Self)
        requires target.abi() == installed::abi(),
        ensures r.events().len() == 0, r.active(), r.actor() == io, r.libc_target() == target,
            r.scope() == Self::start_scope(&io,target),
    {
        let result = Self { io, target,
            sealed: Ghost(false), start: Ghost(io), receipts: Ghost(Seq::empty()) };
        result

    }
}
}

verus! {
impl<I:PathIo,P:PublicationPath,C:Editor<Io=I>> Publication<P,StdFile,C,Error> for Native<I,P,C> {
    type Scope = (Target,I);

    closed spec fn scope(&self) -> Self::Scope { (self.target,self.start@) }

    closed spec fn events(&self) -> Seq<Report<P,C>> {
        receipt_events(self.receipts@)
    }

    #[verifier::prophetic]
    closed spec fn active(&self) -> bool {
        self.body_recorded() && !self.sealed@ && self.end() == self.io.history().len()
    }

    #[verifier::prophetic]
    closed spec fn releasing(&self) -> bool {
        self.returned_calls() && !self.sealed@
    }

    #[verifier::prophetic]
    closed spec fn retired(&self) -> bool {
        self.returned_calls() && self.sealed@
    }

    type OwnerKey = i32;

    closed spec fn owner_key(owner:&StdFile) -> i32 { installed::slot(owner) }

    closed spec fn releases(&self) -> Seq<i32> {
        self.io.history().skip(self.end()).map_values(|item:(Call,Reply)| item.0->Close_1)
    }

    fn seal(&mut self) {
        proof {
            self.sealed = Ghost(true);
        }
    }

    fn retire(&mut self, file:StdFile) {
        let ghost before = *self;
        let ghost fd = installed::slot(&file);
        installed_files::retire_installed(&mut self.io,file);
        proof {
            let old = &before.io;
            let new = &self.io;
            let end = before.end();
            let cut = old.history().len() as int;
            crate::native_commit::retain(&self.start@,old,new);
            advance_receipts(old,new,HOST,self.begin(),self.receipts@,None);
            assert(close_from(new,HOST,end)) by {
                assert forall|i:int| end <= i < new.history().len() implies {
                    let (call,reply) = #[trigger] new.history()[i];
                    let fd = call->Close_1;
                    call==close_call(HOST,fd) && released(new.slots_at(i),new.slots_at(i+1),fd,reply)
                } by {
                    if i < cut {
                        assert(new.history()[i] == old.history()[i]);
                        assert(new.slots_at(i) == old.slots_at(i));
                        assert(new.slots_at(i+1) == old.slots_at(i+1));
                    }
                }
            }
            assert(new.history().skip(end) =~= old.history().skip(end).push((close_call(HOST,fd),new.history().last().1)));
            assert(self.releases() =~= before.releases().push(fd));
        }
    }

    #[verifier::spinoff_prover]
    fn open(&mut self, path:&P) -> (r:Result<StdFile,Error>) {
        let bytes = path.as_bytes();
        observe_call!(self, answer = installed_files::open_installed(&mut self.io,bytes,installed::OPEN_GENERATED),
            Event::Open(*path,answer))
    }

    fn stat(&mut self, file:&StdFile) -> (r:Result<Entry,Error>) {
        observe_call!(self, answer = os(installed_files::status_installed(&mut self.io,StatusSource::Descriptor(file))),
            Event::Stat(*file,answer))
    }

    fn edit(&mut self, file:&StdFile, size:u64, edit:C) -> (r:EditResult) {
        observe_call!(self, answer = checked_edit(&mut self.io,HOST,file,size,edit), Event::Edit(*file,size,edit,answer))
    }

    fn sync(&mut self, file:&StdFile) -> (r:Result<(),Error>) {
        observe_call!(self, answer = installed_files::project(installed_files::sync_installed(&mut self.io,file)),
            Event::Sync(*file,answer))
    }

    fn lookup(&mut self, path:&P) -> (r:Lookup<Entry,Error>) {
        let bytes = path.as_bytes();
        observe_call!(self, answer = lookup(installed_files::status_installed(&mut self.io,StatusSource::Path(None,bytes,false))),
            Event::Lookup(*path,answer))
    }

    #[verifier::spinoff_prover]
    fn parent(&mut self, path:&[u8]) -> (r:Result<StdFile,Error>) {
        let ghost asked = path@;
        observe_call!(self, answer = installed_files::open_installed(&mut self.io,path,installed::OPEN_DIRECTORY),
            Event::Parent(asked,answer))
    }

    fn destination(&mut self, parent:&StdFile, name:&[u8]) -> (r:Lookup<bool,Error>) {
        let ghost asked = name@;
        observe_call!(self, answer = lookup(installed_files::status_installed(&mut self.io,StatusSource::Path(Some(parent),name,false)).map(Entry::is_regular)),
            Event::Destination(*parent,asked,answer))
    }

    fn rename(&mut self, from:&P, parent:&StdFile, name:&[u8], exclusive:bool) -> (r:Result<(),Error>) {
        let path = from.as_bytes();
        let ghost asked = name@;
        observe_call!(self, answer = os(installed_files::rename_installed(&mut self.io,path,parent,name,exclusive)),
            Event::Rename(*from,*parent,asked,exclusive,answer))
    }
}
}
