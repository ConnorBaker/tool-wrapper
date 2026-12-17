//! Relate each staged publication operation to its native Linux observations.

use crate::artifact_admission::{self as admission, Inspection};
use crate::file_identity::{Entry, StatusSource, Version};
use crate::installed_open as installed;
use std::{ffi::OsStr, fs::File as StdFile, io, os::{fd::AsRawFd,unix::ffi::OsStrExt},path::Path};
use crate::native_artifact::{APPEND, Error, F_GETFL, admission_error, rejected};
use crate::native_commit::{
    Abi, Call, DescriptorKey, File, Observations, Reply, allocated, arm, borrowed, carries_slots,
    carry_slots, current_slots, directory, errno, finished, released, rename, rename_call,
    sync_call, unchanged_slots, unit_word, x86,
};
use crate::native_direct_output::{
    PathIo, close_call, direct_open, entry_reply, entry_value,
    stat_at, stat_fd,
};
use crate::native_directory::{Physical, Slots, has_slot};
use crate::native_fcntl::{self, Target};
use crate::native_metadata::{describes, sampled};
use crate::native_task::HOST;
use crate::publication::{
    self, Destination, Event, Lookup, Publication, PublicationPath, RenameMode,
};
use crate::supervised_command::safe_string;
use vstd::prelude::*;

verus! {
pub(super) type History = Seq<(Call,Reply)>;

spec fn looked_up<T>(result:Result<T,i32>) -> Lookup<T,i32> {
    match result {
        Ok(value) => Lookup::Present(value),
        Err(2) => Lookup::Missing(2),
        Err(e) => Lookup::Failed(e),
    }
}

fn lookup<T>(result:Result<T,i32>) -> (r:Lookup<T,i32>)
    ensures r == looked_up(result),
{
    match result {
        Ok(value) => Lookup::Present(value),
        Err(2) => Lookup::Missing(2),
        Err(error) => Lookup::Failed(error),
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
    else { os_lookup(looked_up(regular(after.last().1))) }
}

pub(super) proof fn invalid_initial_path(path:Seq<u8>,after:History)
    requires path.contains(0u8),
    ensures initial_observation(path,after) == Lookup::Failed(Error::Os(22)),
{}

pub(super) fn initial<I:PathIo>(io:&mut I,path:&[u8]) -> (r:Lookup<bool,Error>)
    ensures initially_examined(installed::abi(),path@,old(io).history(),final(io).history()),
        r == initial_observation(path@,final(io).history()), path@.contains(0) ==> r == Lookup::Failed(Error::Os(22)),
{
    lookup_os(lookup(installed_files::status_installed(io,StatusSource::Path(None,path,false)).map(Entry::is_regular)))
}

}

macro_rules! observe_call {
    ($io:ident, $answer:ident = $body:expr, $event:expr, $editor:expr) => {{
        proof_decl! { let ghost previous = *$io; }
        let $answer = $body;
        proof! {
            let receipt = Receipt { end: $io.io.history().len() as int, event: $event, editor: $editor };
            assert(observed(HOST,previous.io.history(),$io.io.history(),receipt)) by {};
            $io.receipts = Ghost(previous.receipts@.push(receipt));
            assert(slot_step(&$io.io,previous.io.history().len() as int,receipt)) by {
                reveal(slot_step);
            }
            $io.record(&previous,receipt);
        }
        $answer
    }};
}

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

pub(super) open spec fn admitted<K:NativeIo>(before:&K,after:&K,abi:Abi,file:File,size:u64,r:Result<u64,admission::Rejection<Error>>) -> bool {
    &&& crate::native_commit::retains(before,after) && unchanged_slots(before,after)
    &&& admission::admitted(preparation(abi,before.history(),after.history()),file,Some(size),r)
    &&& sampled(current_slots(after),after.history()[before.history().len() as int])
}

pub(super) trait Editor: Sized {
    type Io: NativeIo;

    spec fn performed(self, before:&Self::Io, after:History, file:File, size:u64, reply:Result<(),Error>) -> bool;
    spec fn retired(self, before:&Self::Io, after:History, file:File) -> bool;

    fn invoke(self, io:&mut Self::Io, file:&File, size:u64, checked:Ghost<(Abi,Self::Io)>) -> (r:Result<(),Error>)
        requires admitted(&checked@.1,old(io),checked@.0,*file,size,Ok(size)),
        ensures old(io).history().is_prefix_of(final(io).history()),
            self.performed(old(io),final(io).history(),*file,size,r),
            retains(old(io),final(io),file.descriptor);

    fn discard(self, io:&mut Self::Io, file:&File)
        ensures old(io).history().is_prefix_of(final(io).history()),
            self.retired(old(io),final(io).history(),*file),
            retains(old(io),final(io),file.descriptor);
}

// Keep the actor at callback entry. Its actual history and every earlier
// slot table survive the retirement of the descriptor and directory.
pub(super) open spec fn invocation<C:Editor>(archive:&C::Io,editor:C,file:File,version:Version,r:Result<(),Error>)->bool {
    exists|abi:Abi,start:History,end:History,at:C::Io|
        #[trigger] edit_observed(abi,start,end,file,version.size,editor,Some(at),Ok(r))
        && start.is_prefix_of(end) && end.is_prefix_of(archive.history())
        && crate::native_commit::retains(&at,archive)
        && describes(current_slots(&at),file.descriptor,version.identity)
}

pub(super) open spec fn flags_word(raw:i64) -> Reply {
    if raw < 0 { unit_word(raw) } else { Reply::Flags(raw as u32) }
}

pub(super) trait NativeIo: PathIo {
    fn status_flags(&mut self, opcode:u32, file:&File, command:u32) -> (raw:i64)
        ensures -4095 <= raw <= u32::MAX,
            final(self).history() == old(self).history().push(
                (Call::StatusFlags(opcode,file.descriptor,command),flags_word(raw))),
            unchanged_slots(old(self),final(self));
}

pub(super) open spec fn flag_call(abi:Abi,file:File) -> Call {
    let request = native_fcntl::call(abi,file.descriptor,F_GETFL as i32,0);
    Call::StatusFlags(request.opcode,request.fd,request.command as u32)
}

spec fn flags(reply:Reply) -> Result<u32,Error> {
    match reply {
        Reply::Flags(raw) => Ok(raw),
        Reply::Error(e) => Err(Error::Os(e)),
        _ => arbitrary(),
    }
}

fn status_flags<I:NativeIo>(io:&mut I, abi:Abi, file:&File) -> (r:Result<u32,Error>)
    ensures final(io).history() == old(io).history().push(
        (flag_call(abi,*file),final(io).history().last().1)),
        r == flags(final(io).history().last().1),
        (final(io).history().last().1 is Flags || final(io).history().last().1 is Error),
        unchanged_slots(old(io),final(io)),
{
    let opcode = if matches!(abi,Abi::Arm) { arm::__NR_FCNTL } else { x86::__NR_FCNTL };
    let raw = io.status_flags(opcode,file,F_GETFL);
    if raw < 0 { Err(Error::Os(errno(raw))) } else { Ok(raw as u32) }
}

spec fn metadata(reply:Reply) -> Result<(bool,u64),Error> {
    match reply {
        Reply::Metadata(stat) => Ok((stat.mode & 0xf000 == 0x8000,stat.size)),
        Reply::Error(e) => Err(Error::Os(e)),
        _ => arbitrary(),
    }
}

spec fn appended(reply:Reply) -> Result<bool,Error> {
    match flags(reply) {
        Ok(bits) => Ok(bits & APPEND != 0), Err(e) => Err(e),
    }
}

spec fn inspection(abi:Abi, receipt:(Call,Reply)) -> admission::Observation<File,Error> {
    let (call,reply) = receipt;
    match call {
        Call::StatFd(_,descriptor) if call == stat_fd(abi,descriptor) && (reply is Metadata || reply is Error) =>
            admission::Observation::Metadata(DescriptorKey { descriptor },metadata(reply)),
        Call::StatusFlags(_,descriptor,_) if call == flag_call(abi,DescriptorKey { descriptor }) && (reply is Flags || reply is Error) =>
            admission::Observation::Appends(DescriptorKey { descriptor },appended(reply)),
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
pub(super) proof fn regular_input<I:NativeIo>(abi:Abi,before:&I,after:&I,file:File,size:u64)
    requires admitted(before,after,abi,file,size,Ok(size)),
    ensures ({
        let raw = after.history();
        let i = before.history().len() as int;
        &&& raw.len()==i+2
        &&& raw[i].0==stat_fd(abi,file.descriptor)
        &&& raw[i].1 matches Reply::Metadata(s) && s.size==size && s.mode & 0xf000==0x8000
            && (has_slot(current_slots(after),file.descriptor) ==>
                describes(current_slots(after),file.descriptor,(s.dev,s.ino)))
        &&& raw.last().0==flag_call(abi,file)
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


impl<I:NativeIo> admission::Inspection<StdFile,Error> for I {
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
        let result = status_flags(self,HOST,&descriptor(file));
        assert(self.events() =~= old(self).events().push(inspection(HOST,self.history().last())));
        match result { Ok(bits) => Ok(bits & APPEND != 0), Err(error) => Err(error) }
    }
}

pub(super) fn admit_native<I:NativeIo>(io:&mut I,abi:Abi,file:&StdFile,expected:u64)
    -> (r:Result<u64,admission::Rejection<Error>>)
    requires abi == installed::abi(),
    ensures old(io).history().is_prefix_of(final(io).history()),
        admitted(old(io),final(io),abi,key(file),expected,r),
        r is Ok ==> r == Ok(expected),
{
    admission::admit(io,file,Some(expected))
}

pub(super) open spec fn edit_observed<C:Editor>(
    abi:Abi,before:History,after:History,file:File,size:u64,editor:C,cut:Option<C::Io>,r:EditResult,
) -> bool {
    &&& cut matches Some(at)
    &&& before.is_prefix_of(at.history()) && at.history().is_prefix_of(after)
    &&& match r {
        Err(error) => editor.retired(&at,after,file) && exists|cause:admission::Rejection<Error>|
            #[trigger] admission::admitted(preparation(abi,before,at.history()),file,Some(size),Err(cause))
                && rejected(cause) == error,
        Ok(reply) => admission::admitted(preparation(abi,before,at.history()),file,Some(size),Ok(size))
            && editor.performed(&at,after,file,size,reply),
    }
}

impl<I:NativeIo,C:Editor<Io=I>> admission::Editing<File,C,Result<(),Error>> for I {
    type Witness = Ghost<(Abi,I)>;

    closed spec fn ready(&self,file:&File,size:u64,checked:Self::Witness) -> bool {
        admitted(&checked@.1,self,checked@.0,*file,size,Ok(size))
    }

    closed spec fn completed(&self,after:&Self,file:&File,editor:C,invocation:Option<(u64,Result<(),Error>)>) -> bool {
        &&& crate::native_commit::retains(self,after)
        &&& retains(self,after,file.descriptor)
        &&& match invocation {
            Some((size,reply)) => editor.performed(self,after.history(),*file,size,reply),
            None => editor.retired(self,after.history(),*file),
        }
    }

    fn invoke(&mut self,file:&File,size:u64,editor:C,checked:Self::Witness) -> Result<(),Error> {
        editor.invoke(self,file,size,checked)
    }

    fn discard(&mut self,file:&File,editor:C) {
        editor.discard(self,file);
    }
}

fn checked_edit<I:NativeIo,C:Editor<Io=I>>(
    io:&mut I, abi:Abi, file:&StdFile, expected:u64, editor:C, cut:&mut Ghost<Option<I>>,
) -> (r:EditResult)
    requires abi == installed::abi(),
    ensures old(io).history().is_prefix_of(final(io).history()),
        edit_observed(abi,old(io).history(),final(io).history(),key(file),expected,editor,final(cut)@,r),
        final(cut)@ matches Some(at) ==> current_slots(&at)==current_slots(old(io))
            && crate::native_commit::retains(&at,final(io)),
        retains(old(io),final(io),installed::slot(file)),
{
    let ghost baseline = *io;
    let verified = Ghost((abi,baseline));
    let observed = admit_native(io,abi,file,expected);
    let ghost prepared = *io;
    *cut = Ghost(Some(prepared));
    let reply = admission::complete_edit(io,&descriptor(file),observed,editor,verified);
    proof { retain_loan(&baseline,&prepared,io,installed::slot(file)); }
    reply.map_err(admission_error)
}

pub(super) fn checked_on_actor<I:NativeIo,C:Editor<Io=I>>(
    kernel:I,abi:Abi,file:&StdFile,size:u64,editor:C,
) -> (r:(I,EditResult,Ghost<Option<I>>))
    requires abi == installed::abi(),
    ensures crate::native_commit::retains(&kernel,&r.0),
        edit_observed(abi,kernel.history(),r.0.history(),key(file),size,editor,r.2@,r.1),
        r.2@ matches Some(at) ==> current_slots(&at)==current_slots(&kernel) && crate::native_commit::retains(&at,&r.0),
        retains(&kernel,&r.0,installed::slot(file)),
{
    let mut io = kernel;
    let mut cut = Ghost(None);
    let reply = checked_edit(&mut io,abi,file,size,editor,&mut cut);
    (io,reply,cut)
}

pub(super) open spec fn os_result<T>(r:Result<T,i32>) -> Result<T,Error> {
    match r { Ok(value) => Ok(value), Err(e) => Err(Error::Os(e)) }
}

pub(super) fn os<T>(r:Result<T,i32>) -> (out:Result<T,Error>)
    ensures out == os_result(r),
{
    match r { Ok(value) => Ok(value), Err(e) => Err(Error::Os(e)) }
}

spec fn os_lookup<T>(r:Lookup<T,i32>) -> Lookup<T,Error> {
    match r {
        Lookup::Present(value) => Lookup::Present(value),
        Lookup::Missing(e) => Lookup::Missing(Error::Os(e)),
        Lookup::Failed(e) => Lookup::Failed(Error::Os(e)),
    }
}

fn lookup_os<T>(r:Lookup<T,i32>) -> (out:Lookup<T,Error>)
    ensures out == os_lookup(r),
{
    match r {
        Lookup::Present(value) => Lookup::Present(value),
        Lookup::Missing(e) => Lookup::Missing(Error::Os(e)),
        Lookup::Failed(e) => Lookup::Failed(Error::Os(e)),
    }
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
// The editor cut ends admission before invocation or destruction begins.
struct Receipt<P,C:Editor> {
    end: int,
    event: Report<P,C>,
    editor: Option<C::Io>,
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
        Event::Rename(path,_,name,_,r) =>
            (path.bytes().contains(0u8) || name.contains(0u8)) && r == Err(Error::Os(22)),
        _ => false,
    }
}

spec fn observed<P:PublicationPath,C:Editor>(
    abi:Abi, before:History, after:History, receipt:Receipt<P,C>,
) -> bool {
    let (_,reply) = after.last();
    &&& before.is_prefix_of(after)
    &&& if let Event::Edit(file,size,editor,r) = receipt.event {
        edit_observed(abi,before,after,key(&file),size,editor,receipt.editor,r)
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
                && (reply is Metadata || reply is Error) && r == os_lookup(looked_up(entry(reply))),
            Event::Parent(path,r) => !path.contains(0u8)
                && finished(directory(abi,path),before,after,reply)
                && opened_file(reply,r),
            Event::Destination(file,name,r) => !name.contains(0u8)
                && after == before.push((stat_at(abi,installed::slot(&file),name,256),reply))
                && (reply is Metadata || reply is Error) && r == os_lookup(looked_up(regular(reply))),
            Event::Rename(path,file,name,exclusive,r) => !path.bytes().contains(0u8) && !name.contains(0u8)
                && after == before.push((rename_call(abi,-100i32,path.bytes(),installed::slot(&file),name,
                    if exclusive { Some(1) } else { None }),reply))
                && (reply is Done || reply is Error) && r == os_result(unit(reply)),
            Event::Edit(..) => false,
        }
    }
}

spec fn cursor<P,C:Editor>(begin:int,receipts:Seq<Receipt<P,C>>, index:int) -> int {
    if index == 0 { begin } else { receipts[index-1].end }
}

pub(crate) mod installed_files {
    use super::*;
    use crate::{direct, installed_open as native, std_path::spelling};

    pub(crate) closed spec fn trace_agrees<K:Observations>(actor:&K,state:native::State) -> bool {
        &&& native::well_formed(state)
        &&& state.0 == actor.history()
        &&& forall|i:int| 0 <= i < state.1.len() ==> state.1[i] == #[trigger] actor.slots_at(i)
    }

    pub(crate) proof fn follows<K:Observations>(before:&K,after:&K,first:native::State,last:native::State)
        requires trace_agrees(before,first), trace_agrees(after,last), native::preserves(first,last)
        ensures crate::native_commit::retains(before,after)
    {
        assert forall|i:int| 0 <= i <= before.history().len()
            implies #[trigger] after.slots_at(i) == before.slots_at(i) by {
            assert(first.1[i] == last.1[i]);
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

    pub(crate) fn sync_installed<K:NativeIo>(actor:&mut K,file:&StdFile) -> (r:io::Result<()>)
        ensures r matches Err(error) ==> crate::std_wait::io_errno(&error) is Some,
            unchanged_slots(old(actor),final(actor)),
            finished(sync_call(native::abi(),native::slot(file)),old(actor).history(),final(actor).history(),
                crate::native_commit::unit_reply(native::convert(r)))
    {
        let ghost input = *actor;
        let trace = actor.file_trace();
        let ghost before = trace@;
        let reply = native::sync_file(file,trace);
        let ghost after = trace@;
        proof { stable(&input,actor,before,after); }
        reply
    }

    pub(crate) fn open_installed<K:PathIo>(actor:&mut K,bytes:&[u8],mode:native::OpenMode) -> (r:Result<StdFile,Error>)
        ensures crate::native_commit::retains(old(actor),final(actor)),
            bytes@.contains(0u8) ==> r == Err(Error::Os(22)) && unchanged_slots(old(actor),final(actor))
                && old(actor).history() == final(actor).history(),
            !bytes@.contains(0u8) ==> {
                let request = mode.request(bytes@);
                let reply = final(actor).history().last().1;
                &&& finished(request,old(actor).history(),final(actor).history(),reply)
                &&& opened_file(reply,r)
                &&& crate::native_commit::opening(old(actor),final(actor),request,reply)
            },
            r matches Ok(file) ==> borrowed(current_slots(final(actor)),native::slot(&file),native::description(&file))
    {
        let ghost input = *actor;
        let word = OsStr::from_bytes(bytes);
        proof { crate::std_os_str::borrowed_argument(word); }
        let path = Path::new(word);
        let trace = actor.file_trace();
        let ghost before = trace@;
        let reply = native::open_file(path,mode,trace);
        let ghost after = trace@;
        proof {
            follows(&input,actor,before,after);
            let call = mode.request(bytes@);
            assert(native::opened(bytes@,call,before,after,native::convert(reply)));
            let ghost end = actor.history().len() as int;
            assert(after.1[end] == actor.slots_at(end));
            assert forall|i:int| input.history().len() <= i < actor.history().len()
                implies #[trigger] actor.slots_at(i) == current_slots(&input) by {
                assert(after.1[i] == before.1.last());
            }
            if let Ok(file) = &reply { assert(native::owns(after,file)); }
        }
        project(reply)
    }

    pub(crate) fn status_installed<K:PathIo>(actor:&mut K,source:StatusSource<'_>) -> (r:Result<Entry,i32>)
        ensures unchanged_slots(old(actor),final(actor)),
            source.recorded(current_slots(old(actor)),old(actor).history(),final(actor).history(),r),
    {
        let ghost input = *actor;
        let trace = actor.file_trace();
        let ghost before = trace@;
        let reply = crate::file_identity::status(source,trace);
        let ghost after = trace@;
        proof { stable(&input,actor,before,after); }
        raw(reply)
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

    pub(crate) fn close_installed<I:NativeIo>(io:&mut I,target:Target,file:StdFile) -> (r:direct::Close<Error>)
        requires target.abi() == native::abi(),
        ensures crate::native_commit::retains(old(io),final(io)), crate::native_direct_output::closed(old(io),final(io),target,native::slot(&file),r),
    {
        let ghost original = *io;
        let trace = io.file_trace();
        let ghost before = trace@;
        let reply = native::close_output(file,Ghost(target),trace);
        let ghost after = trace@;
        proof {
            follows(&original,io,before,after);
            assert(before.1.last() == current_slots(&original));
            assert(after.1.last() == current_slots(io));
        }
        match reply {
            direct::Close::Released => direct::Close::Released,
            direct::Close::Interrupted => direct::Close::Interrupted,
            direct::Close::Failed(error) => direct::Close::Failed(Error::Os(error.raw_os_error().unwrap())),
        }
    }

    pub(crate) fn retire_installed<K:PathIo>(actor:&mut K,file:StdFile)
        ensures crate::native_commit::retains(old(actor),final(actor)),
            final(actor).history() == old(actor).history().push((close_call(native::abi(),native::slot(&file)),final(actor).history().last().1)),
            released(current_slots(old(actor)),current_slots(final(actor)),native::slot(&file),final(actor).history().last().1)
    {
        let ghost original = *actor;
        let trace = actor.file_trace();
        let ghost before = trace@;
        native::retire_file(file,trace);
        let ghost after = trace@;
        proof {
            follows(&original,actor,before,after);
            assert(before.1[original.history().len() as int] == current_slots(&original));
            assert(after.1[actor.history().len() as int] == current_slots(actor));
        }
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
        &&& receipt.editor matches Some(at) ==> current_slots(&at)==first && at.history().len()<=to
            && forall|i:int| 0<=i<=at.history().len() ==> #[trigger] io.slots_at(i)==at.slots_at(i)
        &&& has_slot(first,installed::slot(&file)) ==>
            forall|i:int| from <= i <= to ==> borrowed(#[trigger] io.slots_at(i),
                installed::slot(&file),first[installed::slot(&file) as u32].descriptor.description)
    } else {
        forall|i:int| from <= i <= to ==> #[trigger] io.slots_at(i) == first
    }
}

spec fn evidenced<I:Observations,P:PublicationPath,C:Editor>(io:&I,abi:Abi,from:int,receipt:Receipt<P,C>) -> bool {
    observed(abi,io.history().take(from),io.history().take(receipt.end),receipt)
        && slot_step(io,from,receipt)
}

spec fn journal<I:Observations,P:PublicationPath,C:Editor>(io:&I,abi:Abi,start:int,receipts:Seq<Receipt<P,C>>) -> bool {
    let end = cursor(start,receipts,receipts.len() as int);
    &&& 0 <= start <= end <= io.history().len()
    &&& forall|i:int| 0 <= i < receipts.len() ==> {
        let receipt = #[trigger] receipts[i];
        let from = cursor(start,receipts,i);
        &&& start <= from <= receipt.end <= end
        &&& evidenced(io,abi,from,receipt)
    }
}

proof fn carry_receipt<I:Observations,P:PublicationPath,C:Editor>(old:&I,new:&I,abi:Abi,from:int,receipt:Receipt<P,C>)
    requires 0 <= from <= receipt.end <= old.history().len(),
        crate::native_commit::retains(old,new), evidenced(old,abi,from,receipt),
    ensures evidenced(new,abi,from,receipt),
{
    reveal(slot_step);
    let to = receipt.end;
    assert(old.history().take(from) =~= new.history().take(from));
    assert(old.history().take(to) =~= new.history().take(to));
    if from < to && (receipt.event is Open || receipt.event is Parent || receipt.event is Stat) {
        assert(old.history()[to-1] == new.history()[to-1]);
    }
}

proof fn keeps_original<I:Observations,P,C:Editor>(
    io:&I, from:int, receipt:Receipt<P,C>, fd:i32, description:int,
)
    requires slot_step(io,from,receipt), from <= receipt.end,
        borrowed(io.slots_at(from),fd,description),
        receipt.event matches Event::Edit(file,..) ==> installed::slot(&file) == fd,
    ensures forall|i:int| from <= i <= receipt.end ==>
        borrowed(#[trigger] io.slots_at(i),fd,description),
{
    reveal(slot_step);
    let to = receipt.end;
    assert forall|i:int| from <= i <= to implies borrowed(#[trigger] io.slots_at(i),fd,description) by {
        if from < to && (receipt.event is Parent || receipt.event is Open) {
            if i == to {
                if let Reply::Opened(other) = io.history()[to-1].1 {
                    assert(other >= 0 && fd >= 0 && other as u32 != fd as u32);
                }
            } else {
                assert(io.slots_at(i) == io.slots_at(from));
            }
        }
    }
}

proof fn advance_receipts<I:Observations,P:PublicationPath,C:Editor>(old:&I,new:&I,abi:Abi,start:int,prior:Seq<Receipt<P,C>>,added:Option<Receipt<P,C>>)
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
pub(super) struct Native<I:NativeIo,P:PublicationPath,C:Editor<Io=I>> {
    io: I,
    target: Target,
    sealed: Ghost<bool>,
    start: Ghost<I>,
    receipts: Ghost<Seq<Receipt<P,C>>>,
}

impl<I:NativeIo,P:PublicationPath,C:Editor<Io=I>> Native<I,P,C> {
    spec fn begin(&self) -> int { self.start@.history().len() as int }

    spec fn end(&self) -> int { cursor(self.begin(),self.receipts@,self.receipts@.len() as int) }

    spec fn start_retained(&self) -> bool { crate::native_commit::retains(&self.start@,&self.io) }

    pub(super) closed spec fn native_receipts(&self) -> bool {
        journal(&self.io,HOST,self.begin(),self.receipts@)
    }

    pub(super) closed spec fn retirement_cut(&self) -> int {
        self.io.history().len() as int
    }

    spec fn body_recorded(&self) -> bool {
        self.native_receipts() && self.start_retained()
            && self.body_lifetimes() && self.target.abi() == HOST
    }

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
                &&& if name.contains(0u8) { self.prefix(6) == self.prefix(7) }
                    else { self.last(6).0 == stat_at(HOST,fd,name,256) }
                &&& log.len() >= 8 ==> if staged.bytes().contains(0u8) || name.contains(0u8) {
                    self.prefix(7) == self.prefix(8)
                } else {
                    self.last(7).0 == rename_call(HOST,-100i32,staged.bytes(),fd,name,
                        if mode is Create { Some(1) } else { None })
                }
                &&& log.len() == 9 ==> finished(sync_call(HOST,fd),self.prefix(8),self.prefix(9),self.last(8).1)
            })
    }

    #[verifier::rlimit(30)]
    proof fn observed_at(&self, i:int)
        requires self.native_receipts(), 0 <= i < self.receipts@.len(),
        ensures observed::<P,C>(HOST,self.prefix(i),self.prefix(i+1),self.receipts@[i]),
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
        reveal(Native::body_lifetimes);
        self.observed_at(1);
        self.observed_at(2);
        if let Event::Edit(file,size,editor,Ok(r))=self.events()[2] {
            let cut = self.receipts@[2];
            let from = cursor(self.begin(),self.receipts@,2);
            let prior = cursor(self.begin(),self.receipts@,1);
            assert(slot_step(&self.io,prior,self.receipts@[1]));
            assert(self.io.history()[from-1]==self.last(1));
            let at=cut.editor->Some_0;
            assert(edit_observed(HOST,self.prefix(2),self.prefix(3),key(&file),size,editor,Some(at),Ok(r)));
            assert(slot_step(&self.io,from,cut));
            reveal(slot_step);
            assert(self.acquired(0) == Some(file));
            assert(self.live(installed::slot(&file),0));
            assert(has_slot(self.io.slots_at(from),installed::slot(&file)));
            assert(self.prefix(3).is_prefix_of(self.actor().history()));
            assert(self.actor().history().take(at.history().len() as int) =~= at.history());
            crate::native_commit::retain(&at,&self.actor(),archive);
            assert(archive.history().take(cut.end) =~= self.prefix(3));
        }
    }

    pub(super) proof fn prove_native_commit(&self, staged:P, dest:Destination, mode:RenameMode)
        requires self.native_receipts(), publication::commit_operands(self.events(),staged,dest,mode),
        ensures self.native_commit(staged,dest,mode),
    {
        let log = self.events();
        if log.len() >= 7 {
            self.observed_at(5);
            self.observed_at(6);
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

    spec fn description(&self, opening:int) -> int {
        installed::description(&self.acquired(opening).unwrap())
    }

    spec fn live(&self, fd:i32, opening:int) -> bool {
        let born = self.receipts@[opening].end;
        &&& 0 <= opening < self.receipts@.len()
        &&& born <= self.end()
        &&& forall|i:int| born <= i <= self.end() ==>
            borrowed(#[trigger] self.io.slots_at(i),fd,self.description(opening))
    }

    // Carry the body lifetime as each receipt is recorded. Retirement retains
    // those same historical cuts while removing the owners in reverse order.
    #[verifier::opaque]
    spec fn body_lifetimes(&self) -> bool {
        publication::owner_operands(self.events()) ==> {
            &&& forall|i:int| 0 <= i < self.events().len() && (i == 0 || i == 5) ==>
                (#[trigger] self.acquired(i) matches Some(file) ==> self.live(installed::slot(&file),i))
            &&& self.events().len() > 5 ==> match (self.acquired(0),self.acquired(5)) {
                (Some(file),Some(dir)) => installed::slot(&file) != installed::slot(&dir)
                    && self.description(0) != self.description(5),
                _ => true,
            }
        }
    }

    #[verifier::spinoff_prover]
    #[verifier::rlimit(100)]
    proof fn extend_lifetimes(&self, prior:&Self, added:Option<Receipt<P,C>>)
        requires prior.body_lifetimes(), prior.native_receipts(), self.native_receipts(),
            self.begin() == prior.begin(), crate::native_commit::retains(&prior.io,&self.io),
            self.receipts@ == match added { Some(r) => prior.receipts@.push(r), None => prior.receipts@ },
            prior.end() == prior.io.history().len() || added is None,
        ensures self.body_lifetimes(),
    {
        reveal(Native::body_lifetimes);
        let log = self.events();
        let old = prior.events();
        if publication::owner_operands(log) {
            assert forall|i:int| 0 <= i < old.len() implies old[i] == log[i] by {
                assert(prior.receipts@[i] == self.receipts@[i]);
            }
            publication::owner_operand_prefix(log,old);
            let raw = &self.io;
            if let (true,Some(file),Some(dir)) = (old.len() == 5 && log.len() == 6,
                self.acquired(0),self.acquired(5)) {
                self.observed_at(5);
                reveal(slot_step);
                let end = self.receipts@[5].end;
                let (call,reply) = raw.history()[end-1];
                assert(reply == Reply::Opened(installed::slot(&dir)));
                assert(prior.live(installed::slot(&file),0));
                crate::native_commit::new_open_is_distinct(raw.slots_at(prior.end()),raw.slots_at(end),
                    call,installed::slot(&dir),installed::slot(&file),self.description(0));
            }
            assert forall|i:int| 0 <= i < log.len() && (i == 0 || i == 5)
                implies (#[trigger] self.acquired(i) matches Some(file) ==> self.live(installed::slot(&file),i)) by {
                if let Some(file) = self.acquired(i) {
                    let fd = installed::slot(&file);
                    let born = self.receipts@[i].end;
                    self.observed_at(i);
                    assert forall|cut:int| born <= cut <= self.end()
                        implies borrowed(#[trigger] raw.slots_at(cut),fd,self.description(i)) by {
                        if i == old.len() {
                            assert(cut == born && cut == self.end());
                            reveal(slot_step);
                        } else {
                            assert(prior.acquired(i) == Some(file));
                            assert(prior.live(fd,i));
                            if cut > prior.end() {
                                let last = old.len() as int;
                                self.observed_at(last);
                                let next = self.receipts@[last];
                                assert(cursor(self.begin(),self.receipts@,last) == prior.end());
                                if next.event is Edit { assert(last == 2 && i == 0); }
                                keeps_original(raw,prior.end(),next,fd,self.description(i));
                            }
                        }
                    }
                }
            }
        }
    }

    pub(super) closed spec fn publication_descriptors(&self) -> bool {
        let log = self.events();
        let slots_at_return = self.io.slots_at(self.retirement_cut());
        &&& self.retired() && self.releases() == publication::released(log).map_values(|owner:StdFile| Self::owner_key(&owner))
        &&& (log.len() > 0 ==> (log[0] matches Event::Open(_,Ok(file)) ==>
            self.live(installed::slot(&file),0) && !has_slot(slots_at_return,installed::slot(&file))))
        &&& (log.len() > 5 ==> (log[5] matches Event::Parent(_,Ok(dir)) ==>
            self.live(installed::slot(&dir),5) && !has_slot(slots_at_return,installed::slot(&dir))
                && (log[0] matches Event::Open(_,Ok(file)) && installed::slot(&file) != installed::slot(&dir)
                    && self.description(0) != self.description(5))))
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
    #[verifier::rlimit(100)]
    pub(super) proof fn prove_publication_descriptors(&self)
        requires self.retired(), publication::owner_operands(self.events()),
            self.releases() == publication::released(self.events()).map_values(|owner:StdFile| Self::owner_key(&owner)),
        ensures self.publication_descriptors(),
    {
        reveal(Native::body_lifetimes);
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
            assert(self.live(fd,0));
            match (log.len() > 5,log[5]) {
                (true,Event::Parent(_,Ok(dir))) => {
                    assert(self.live(installed::slot(&dir),5));
                    assert(self.releases() =~= seq![installed::slot(&dir),fd]);
                    self.observed_release(dir,0);
                    assert(borrowed(raw.slots_at(end+1),fd,self.description(0)));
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
            observed(HOST,before.io.history(),self.io.history(),receipt),
            carries_slots(&before.io,&self.io),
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
        self.extend_lifetimes(before,Some(receipt));
    }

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
        proof { reveal(Native::body_lifetimes); }
        let result = Self { io, target,
            sealed: Ghost(false), start: Ghost(io), receipts: Ghost(Seq::empty()) };
        result

    }
}
}

verus! {
impl<I:NativeIo,P:PublicationPath,C:Editor<Io=I>> Publication<P,StdFile,C,Error> for Native<I,P,C> {
    type Scope = (Target,I);

    closed spec fn scope(&self) -> Self::Scope { (self.target,self.start@) }

    closed spec fn events(&self) -> Seq<Report<P,C>> {
        receipt_events(self.receipts@)
    }

    closed spec fn active(&self) -> bool {
        self.body_recorded() && !self.sealed@ && self.end() == self.io.history().len()
    }

    closed spec fn releasing(&self) -> bool {
        self.returned_calls() && !self.sealed@
    }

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
            reveal(Native::body_lifetimes);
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
            self.extend_lifetimes(&before,None);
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
        observe_call!(self, answer = installed_files::open_installed(&mut self.io,bytes,installed::OpenMode::Generated),
            Event::Open(*path,answer), None)
    }

    fn stat(&mut self, file:&StdFile) -> (r:Result<Entry,Error>) {
        observe_call!(self, answer = os(installed_files::status_installed(&mut self.io,StatusSource::Descriptor(file))),
            Event::Stat(*file,answer), None)
    }

    fn edit(&mut self, file:&StdFile, size:u64, edit:C) -> (r:EditResult) {
        let mut cut = Ghost(None);
        observe_call!(self, answer = checked_edit(&mut self.io,HOST,file,size,edit,&mut cut), Event::Edit(*file,size,edit,answer), cut.view())
    }

    fn sync(&mut self, file:&StdFile) -> (r:Result<(),Error>) {
        observe_call!(self, answer = installed_files::project(installed_files::sync_installed(&mut self.io,file)),
            Event::Sync(*file,answer), None)
    }

    fn lookup(&mut self, path:&P) -> (r:Lookup<Entry,Error>) {
        let bytes = path.as_bytes();
        observe_call!(self, answer = lookup_os(lookup(installed_files::status_installed(&mut self.io,StatusSource::Path(None,bytes,false)))),
            Event::Lookup(*path,answer), None)
    }

    #[verifier::spinoff_prover]
    fn parent(&mut self, path:&[u8]) -> (r:Result<StdFile,Error>) {
        let ghost asked = path@;
        observe_call!(self, answer = installed_files::open_installed(&mut self.io,path,installed::OpenMode::Directory),
            Event::Parent(asked,answer), None)
    }

    fn destination(&mut self, parent:&StdFile, name:&[u8]) -> (r:Lookup<bool,Error>) {
        let ghost asked = name@;
        observe_call!(self, answer = lookup_os(lookup(installed_files::status_installed(&mut self.io,StatusSource::Path(Some(parent),name,false)).map(Entry::is_regular))),
            Event::Destination(*parent,asked,answer), None)
    }

    #[verifier::spinoff_prover]
    fn rename(&mut self, from:&P, parent:&StdFile, name:&[u8], exclusive:bool) -> (r:Result<(),Error>) {
        let path = from.as_bytes();
        let ghost asked = name@;
        observe_call!(self, answer = if safe_string(path) && safe_string(name) {
            os(rename(&mut self.io,HOST,path,&DescriptorKey { descriptor:parent.as_raw_fd() },name,exclusive))
        } else { Err(Error::Os(22)) }, Event::Rename(*from,*parent,asked,exclusive,answer), None)
    }
}
}
