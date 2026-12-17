//! Relate each staged publication operation to its native Linux observations.

use crate::artifact_admission::{self as admission, Inspection};
use crate::file_identity::{Entry, Version};
use crate::native_artifact::{APPEND, Error, F_GETFL, admission_error, rejected};
use crate::native_commit::{
    Abi, Call, File, Observations, Reply, allocated, architecture, arm, borrowed, carries_slots,
    carry_slots, current_slots, directory, errno, finished, parent, released, rename, rename_call,
    sync_call, unchanged_slots, unit_word, x86,
};
use crate::native_direct_output::{
    PathIo, close_call, direct_open, entry_at, entry_from_file, entry_reply, entry_value, fstat,
    open_output, regular_mode, retire_file, stat_at, stat_fd,
};
use crate::native_directory::{Physical, Slots, has_slot};
use crate::native_fcntl::{self, Target};
use crate::native_metadata::{describes, sampled};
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

spec fn examined(abi:Abi,fd:i32,name:Seq<u8>,seen:Lookup<bool,i32>,before:History,after:History) -> bool {
    &&& after == before.push((stat_at(abi,fd,name,256),after.last().1))
    &&& (after.last().1 is Metadata || after.last().1 is Error)
    &&& seen == looked_up(regular(after.last().1))
}

pub(super) closed spec fn initially_examined(
    abi:Abi,path:Seq<u8>,before:History,after:History,
) -> bool {
    if path.contains(0) { after == before }
    else { examined(abi,-100i32,path,initial_observation(path,after),before,after) }
}

pub(super) closed spec fn initial_observation(path:Seq<u8>,after:History) -> Lookup<bool,i32> {
    if path.contains(0) { Lookup::Failed(22) } else { looked_up(regular(after.last().1)) }
}

pub(super) proof fn invalid_initial_path(path:Seq<u8>,after:History)
    requires path.contains(0u8),
    ensures initial_observation(path,after) == Lookup::Failed(22),
{}

pub(super) fn initial<I:PathIo>(io:&mut I,abi:Abi,path:&[u8]) -> (r:Lookup<bool,i32>)
    ensures initially_examined(abi,path@,old(io).history(),final(io).history()),
        r == initial_observation(path@,final(io).history()), path@.contains(0) ==> r == Lookup::Failed(22),
{
    if !safe_string(path) { return lookup(Err(22)); }
    let cwd = match abi { Abi::Arm => arm::AT_FDCWD, Abi::X86 => x86::AT_FDCWD };
    lookup(entry_at(io,abi,cwd,path).map(Entry::is_regular))
}

}

macro_rules! observe_call {
    ($io:ident, $answer:ident = $body:expr, $event:expr, $editor:expr) => {{
        proof_decl! { let ghost previous = *$io; }
        let $answer = $body;
        proof! {
            let receipt = Receipt { end: $io.io.kernel.history().len() as int, event: $event, editor: $editor };
            $io.receipts = Ghost(previous.receipts@.push(receipt));
            reveal(slot_step);
            $io.record(&previous,receipt);
        }
        $answer
    }};
}

verus! {

type EditResult = Result<Result<(),Error>,Error>;
type Report<P,C> = Event<P,File,C,Error>;

pub(super) open spec fn retains<I:Observations>(before:&I, after:&I, fd:i32) -> bool {
    &&& carries_slots(before,after)
    &&& has_slot(current_slots(before),fd) ==>
        forall|i:int| before.history().len() <= i <= after.history().len() ==>
            borrowed(#[trigger] after.slots_at(i),fd,current_slots(before)[fd as u32].descriptor.description)
}

pub(super) proof fn retained_after_preparation<I:Observations>(before:&I, during:&I, after:&I, fd:i32)
    requires unchanged_slots(before,during), retains(during,after,fd),
        before.history().len() <= during.history().len() <= after.history().len(),
    ensures retains(before,after,fd),
{
    carry_slots(before,during,after);
    if has_slot(current_slots(before),fd) {
        assert(current_slots(during) == current_slots(before));
        assert forall|i:int| before.history().len() <= i <= after.history().len()
            implies borrowed(#[trigger] after.slots_at(i),fd,current_slots(before)[fd as u32].descriptor.description) by {
            if i <= during.history().len() {
                assert(after.slots_at(i) == during.slots_at(i));
            }
        }
    }
}

pub(super) open spec fn admitted<K:NativeIo>(before:&K,after:&K,abi:Abi,file:File,size:u64,r:Result<u64,admission::Rejection<Error>>) -> bool {
    &&& crate::native_commit::retains(before,after) && unchanged_slots(before,after)
    &&& admission::admitted(preparation(abi,before.history(),after.history()),file,Some(size),r)
    &&& sampled::<K>(current_slots(after),after.history()[before.history().len() as int])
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
        && describes::<C::Io>(current_slots(&at),file.descriptor,version.identity)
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
            admission::Observation::Metadata(File { descriptor },metadata(reply)),
        Call::StatusFlags(_,descriptor,_) if call == flag_call(abi,File { descriptor }) && (reply is Flags || reply is Error) =>
            admission::Observation::Appends(File { descriptor },appended(reply)),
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
                describes::<I>(current_slots(after),file.descriptor,(s.dev,s.ino)))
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


proof fn inspection_appends(abi:Abi,before:History,after:History,cut:int)
    requires after == before.push(after.last()), 0 <= cut <= before.len(),
    ensures after.take(cut) =~= before.take(cut),
        inspection_history(abi,after) =~=
            inspection_history(abi,before).push(inspection(abi,after.last())),
{
    assert forall|i:int| 0 <= i < before.len() implies #[trigger] after[i] == before[i] by {}
}

spec fn bounded_cut(start:int,len:nat) -> int {
    if start < 0 { 0 } else if start > len { len as int } else { start }
}

proof fn inspection_slots<I:NativeIo>(before:&I, after:&I, cut:int)
    requires unchanged_slots(before,after), 0 <= cut <= before.history().len() <= after.history().len(),
    ensures
        Seq::new((cut+1) as nat, |i:int| before.slots_at(i)) =~=
            Seq::new((cut+1) as nat, |i:int| after.slots_at(i)),
        (forall|i:int| cut <= i <= before.history().len() ==>
            #[trigger] before.slots_at(i) == before.slots_at(cut))
        == (forall|i:int| cut <= i <= after.history().len() ==>
            #[trigger] after.slots_at(i) == after.slots_at(cut)),
{
    if forall|i:int| cut <= i <= before.history().len() ==> #[trigger] before.slots_at(i) == before.slots_at(cut) {
        assert forall|i:int| cut <= i <= after.history().len()
            implies #[trigger] after.slots_at(i) == after.slots_at(cut) by {
            assert(before.slots_at(cut) == current_slots(before));
            if i <= before.history().len() { assert(after.slots_at(i) == before.slots_at(i)); }
        }
    }
    if forall|i:int| cut <= i <= after.history().len() ==> #[trigger] after.slots_at(i) == after.slots_at(cut) {
        assert forall|i:int| cut <= i <= before.history().len()
            implies #[trigger] before.slots_at(i) == before.slots_at(cut) by {
            assert(after.slots_at(i) == before.slots_at(i));
            assert(after.slots_at(cut) == before.slots_at(cut));
            assert(after.slots_at(i) == after.slots_at(cut));
        }
    }
}

pub(super) struct Inspect<I:NativeIo> { pub(super) kernel:I, pub(super) abi:Abi, pub(super) begin:Ghost<int> }

impl<I:NativeIo> admission::Inspection<File,Error> for Inspect<I> {
    type Frame = (Abi,int,History,Seq<Slots>,bool);
    closed spec fn frame(&self) -> Self::Frame {
        let cut = bounded_cut(self.begin@,self.kernel.history().len());
        (self.abi,cut,self.kernel.history().take(cut),
            Seq::new((cut+1) as nat, |i:int| self.kernel.slots_at(i)),
            (cut < self.kernel.history().len() ==> sampled::<I>(current_slots(&self.kernel),self.kernel.history()[cut]))
                && forall|i:int| cut <= i <= self.kernel.history().len() ==>
                    #[trigger] self.kernel.slots_at(i) == self.kernel.slots_at(cut))
    }
    closed spec fn events(&self) -> Seq<admission::Observation<File,Error>> {
        inspection_history(self.abi,self.kernel.history())
    }

    fn metadata(&mut self, file:&File) -> (r:Result<(bool,u64),Error>) {
        let ghost baseline = self.kernel;
        let ghost before = self.kernel.history();
        let ghost cut = bounded_cut(self.begin@,before.len());
        proof { self.begin = Ghost(cut); }
        let stat = os(fstat(&mut self.kernel,self.abi,file));
        proof {
            inspection_appends(self.abi,before,self.kernel.history(),cut);
            inspection_slots(&baseline,&self.kernel,cut);
        }
        match stat {
            Ok(info) => Ok((regular_mode(info.mode),info.size)),
            Err(e) => Err(e),
        }
    }

    fn appends(&mut self, file:&File) -> (r:Result<bool,Error>) {
        let ghost baseline = self.kernel;
        let ghost before = self.kernel.history();
        let ghost cut = bounded_cut(self.begin@,before.len());
        proof { self.begin = Ghost(cut); }
        let (io,abi) = (&mut self.kernel,self.abi);
        let result = match status_flags(io,abi,file) {
            Ok(bits) => Ok(bits & APPEND != 0),
            Err(error) => Err(error),
        };
        proof {
            inspection_appends(self.abi,before,self.kernel.history(),cut);
            inspection_slots(&baseline,&self.kernel,cut);
        }
        result
    }
}

pub(super) fn admit_native<I:NativeIo>(io:&mut Inspect<I>, abi:Abi, file:&File, expected:u64)
    -> (r:Result<u64,admission::Rejection<Error>>)
    requires old(io).abi == abi,
    ensures final(io).abi == abi, old(io).kernel.history().is_prefix_of(final(io).kernel.history()),
        admitted(&old(io).kernel,&final(io).kernel,abi,*file,expected,r),
        r is Ok ==> r == Ok(expected),
{
    let ghost baseline = io.kernel;
    let ghost start = io.kernel.history();
    proof { io.begin = Ghost(start.len() as int); }
    let reply = admission::admit(io,file,Some(expected));
    proof {
        let cut = start.len() as int;
        let slots = Seq::new((cut+1) as nat, |i:int| baseline.slots_at(i));
        assert(io.frame() == (abi,cut,start,slots,true));
        assert forall|i:int| 0 <= i <= cut implies #[trigger] io.kernel.slots_at(i) == baseline.slots_at(i) by {
            let actual = Seq::new((cut+1) as nat, |j:int| io.kernel.slots_at(j));
            assert(actual[i] == io.kernel.slots_at(i) && slots[i] == baseline.slots_at(i));
        }
        assert(io.kernel.history().take(start.len() as int) =~= start);
    }
    reply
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

impl<I:NativeIo,C:Editor<Io=I>> admission::Editing<File,C,Result<(),Error>> for Inspect<I> {
    type Witness = Ghost<(Abi,I)>;

    closed spec fn ready(&self,file:&File,size:u64,checked:Self::Witness) -> bool {
        admitted(&checked@.1,&self.kernel,checked@.0,*file,size,Ok(size))
    }

    closed spec fn completed(&self,after:&Self,file:&File,editor:C,invocation:Option<(u64,Result<(),Error>)>) -> bool {
        &&& self.abi == after.abi
        &&& crate::native_commit::retains(&self.kernel,&after.kernel)
        &&& retains(&self.kernel,&after.kernel,file.descriptor)
        &&& match invocation {
            Some((size,reply)) => editor.performed(&self.kernel,after.kernel.history(),*file,size,reply),
            None => editor.retired(&self.kernel,after.kernel.history(),*file),
        }
    }

    fn invoke(&mut self,file:&File,size:u64,editor:C,checked:Self::Witness) -> Result<(),Error> {
        editor.invoke(&mut self.kernel,file,size,checked)
    }

    fn discard(&mut self,file:&File,editor:C) {
        editor.discard(&mut self.kernel,file);
    }
}

fn checked_edit<I:NativeIo,C:Editor<Io=I>>(
    io:&mut Inspect<I>, abi:Abi, file:&File, expected:u64, editor:C, cut:&mut Ghost<Option<I>>,
) -> (r:EditResult)
    requires old(io).abi == abi,
    ensures final(io).abi == abi, old(io).kernel.history().is_prefix_of(final(io).kernel.history()),
        edit_observed(abi,old(io).kernel.history(),final(io).kernel.history(),*file,expected,editor,final(cut)@,r),
        final(cut)@ matches Some(at) ==> current_slots(&at)==current_slots(&old(io).kernel)
            && crate::native_commit::retains(&at,&final(io).kernel),
        retains(&old(io).kernel,&final(io).kernel,file.descriptor),
{
    let ghost baseline = io.kernel;
    let verified = Ghost((abi,baseline));
    let observed = admit_native(io,abi,file,expected);
    let ghost prepared = io.kernel;
    *cut = Ghost(Some(prepared));
    let reply = admission::complete_edit(io,file,observed,editor,verified);
    proof { retained_after_preparation(&baseline,&prepared,&io.kernel,file.descriptor); }
    reply.map_err(admission_error)
}

pub(super) fn checked_on_actor<I:NativeIo,C:Editor<Io=I>>(
    kernel:I,abi:Abi,file:&File,size:u64,editor:C,
) -> (r:(I,EditResult,Ghost<Option<I>>))
    ensures crate::native_commit::retains(&kernel,&r.0),
        edit_observed(abi,kernel.history(),r.0.history(),*file,size,editor,r.2@,r.1),
        r.2@ matches Some(at) ==> current_slots(&at)==current_slots(&kernel) && crate::native_commit::retains(&at,&r.0),
        retains(&kernel,&r.0,file.descriptor),
{
    let mut io = Inspect { kernel,abi,begin:Ghost(0) };
    let mut cut = Ghost(None);
    let reply = checked_edit(&mut io,abi,file,size,editor,&mut cut);
    (io.kernel,reply,cut)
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

spec fn opened_file(reply:Reply) -> Result<File,i32> {
    match reply {
        Reply::Opened(descriptor) => Ok(File { descriptor }),
        Reply::Error(e) => Err(e),
        _ => arbitrary(),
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
        edit_observed(abi,before,after,file,size,editor,receipt.editor,r)
    } else if before == after {
        invalid(receipt.event)
    } else {
        match receipt.event {
            Event::Open(path,r) => !path.bytes().contains(0u8)
                && finished(direct_open(abi,path.bytes()),before,after,reply)
                && (reply is Opened || reply is Error) && r == os_result(opened_file(reply)),
            Event::Stat(file,r) => after == before.push((stat_fd(abi,file.descriptor),reply))
                && (reply is Metadata || reply is Error) && r == os_result(entry(reply)),
            Event::Sync(file,r) => finished(sync_call(abi,file.descriptor),before,after,reply)
                && (reply is Done || reply is Error) && r == os_result(unit(reply)),
            Event::Lookup(path,r) => !path.bytes().contains(0u8)
                && after == before.push((stat_at(abi,-100i32,path.bytes(),256),reply))
                && (reply is Metadata || reply is Error) && r == os_lookup(looked_up(entry(reply))),
            Event::Parent(path,r) => !path.contains(0u8)
                && finished(directory(abi,path),before,after,reply)
                && (reply is Opened || reply is Error) && r == os_result(opened_file(reply)),
            Event::Destination(file,name,r) => !name.contains(0u8)
                && after == before.push((stat_at(abi,file.descriptor,name,256),reply))
                && (reply is Metadata || reply is Error) && r == os_lookup(looked_up(regular(reply))),
            Event::Rename(path,file,name,exclusive,r) => !path.bytes().contains(0u8) && !name.contains(0u8)
                && after == before.push((rename_call(abi,-100i32,path.bytes(),file.descriptor,name,
                    if exclusive { Some(1) } else { None }),reply))
                && (reply is Done || reply is Error) && r == os_result(unit(reply)),
            Event::Edit(..) => false,
        }
    }
}

spec fn cursor<P,C:Editor>(begin:int,receipts:Seq<Receipt<P,C>>, index:int) -> int {
    if index == 0 { begin } else { receipts[index-1].end }
}

#[verifier::opaque]
spec fn slot_step<I:Observations,P,C:Editor>(io:&I, from:int, receipt:Receipt<P,C>) -> bool {
    let to = receipt.end;
    let first = io.slots_at(from);
    &&& receipt.event is Stat ==> from < to && sampled::<I>(first,io.history()[to-1])
    &&& if from < to && (receipt.event is Open || receipt.event is Parent) {
        let (call,reply) = io.history()[to-1];
        &&& allocated(first,io.slots_at(to),call,reply)
        &&& forall|i:int| from <= i < to ==> #[trigger] io.slots_at(i) == first
    } else if let Event::Edit(file,..) = receipt.event {
        &&& receipt.editor matches Some(at) ==> current_slots(&at)==first && at.history().len()<=to
            && forall|i:int| 0<=i<=at.history().len() ==> #[trigger] io.slots_at(i)==at.slots_at(i)
        &&& has_slot(first,file.descriptor) ==>
            forall|i:int| from <= i <= to ==> borrowed(#[trigger] io.slots_at(i),
                file.descriptor,first[file.descriptor as u32].descriptor.description)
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
        receipt.event matches Event::Edit(file,..) ==> file.descriptor == fd,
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

proof fn append_receipt<I:Observations,P:PublicationPath,C:Editor>(old:&I,new:&I,abi:Abi,start:int,prior:Seq<Receipt<P,C>>,receipt:Receipt<P,C>)
    requires journal(old,abi,start,prior), crate::native_commit::retains(old,new),
        cursor(start,prior,prior.len() as int) == old.history().len(),
        receipt.end == new.history().len(), evidenced(new,abi,old.history().len() as int,receipt),
    ensures journal(new,abi,start,prior.push(receipt)),
{
    let next = prior.push(receipt);
    assert forall|i:int| 0 <= i < next.len() implies {
        let receipt = #[trigger] next[i];
        let from = cursor(start,next,i);
        &&& start <= from <= receipt.end <= new.history().len()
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

proof fn retain_receipts<I:Observations,P:PublicationPath,C:Editor>(
    before:&I, after:&I, abi:Abi, start:int, receipts:Seq<Receipt<P,C>>,
)
    requires crate::native_commit::retains(before,after), journal(before,abi,start,receipts),
    ensures journal(after,abi,start,receipts),
{
    assert forall|i:int| 0 <= i < receipts.len() implies evidenced(after,abi,cursor(start,receipts,i),#[trigger] receipts[i]) by {
        carry_receipt(before,after,abi,cursor(start,receipts,i),receipts[i]);
    }
}

#[verifier::reject_recursive_types(I)]
#[verifier::reject_recursive_types(P)]
#[verifier::reject_recursive_types(C)]
pub(super) struct Native<I:NativeIo,P:PublicationPath,C:Editor<Io=I>> {
    io: Inspect<I>,
    target: Target,
    sealed: Ghost<bool>,
    start: Ghost<I>,
    receipts: Ghost<Seq<Receipt<P,C>>>,
}

impl<I:NativeIo,P:PublicationPath,C:Editor<Io=I>> Native<I,P,C> {
    spec fn begin(&self) -> int { self.start@.history().len() as int }

    spec fn end(&self) -> int { cursor(self.begin(),self.receipts@,self.receipts@.len() as int) }

    spec fn start_retained(&self) -> bool { crate::native_commit::retains(&self.start@,&self.io.kernel) }

    pub(super) closed spec fn native_receipts(&self) -> bool {
        journal(&self.io.kernel,self.io.abi,self.begin(),self.receipts@)
    }

    pub(super) closed spec fn retirement_cut(&self) -> int {
        self.io.kernel.history().len() as int
    }

    spec fn returned_calls(&self) -> bool {
        self.native_receipts() && self.start_retained()
            && self.target.abi() == self.io.abi
            && self.end() <= self.io.kernel.history().len()
            && close_from(&self.io.kernel,self.io.abi,self.end())
    }

    pub(super) proof fn prove_native_receipts(&self)
        requires self.retired(),
        ensures self.native_receipts(),
    {}

    spec fn prefix(&self, i:int) -> History {
        self.io.kernel.history().take(cursor(self.begin(),self.receipts@,i))
    }

    spec fn last(&self, i:int) -> (Call,Reply) { self.prefix(i+1).last() }

    pub(super) closed spec fn native_commit(&self, staged:P, dest:Destination, mode:RenameMode) -> bool {
        let log = self.events();
        let (path,name) = dest;
        log.len() >= 7 ==> (log[5] matches Event::Parent(_,Ok(file)) && {
                let fd = file.descriptor;
                &&& self.last(5) == (directory(self.io.abi,path),Reply::Opened(fd))
                &&& if name.contains(0u8) { self.prefix(6) == self.prefix(7) }
                    else { self.last(6).0 == stat_at(self.io.abi,fd,name,256) }
                &&& log.len() >= 8 ==> if staged.bytes().contains(0u8) || name.contains(0u8) {
                    self.prefix(7) == self.prefix(8)
                } else {
                    self.last(7).0 == rename_call(self.io.abi,-100i32,staged.bytes(),fd,name,
                        if mode is Create { Some(1) } else { None })
                }
                &&& log.len() == 9 ==> finished(sync_call(self.io.abi,fd),self.prefix(8),self.prefix(9),self.last(8).1)
            })
    }

    #[verifier::rlimit(30)]
    proof fn observed_at(&self, i:int)
        requires self.native_receipts(), 0 <= i < self.receipts@.len(),
        ensures observed::<P,C>(self.io.abi,self.prefix(i),self.prefix(i+1),self.receipts@[i]),
            slot_step(&self.io.kernel,cursor(self.begin(),self.receipts@,i),self.receipts@[i]),
            self.events()[i] == self.receipts@[i].event,
            self.begin() <= cursor(self.begin(),self.receipts@,i) <= self.receipts@[i].end <= self.end(),
    {}

    pub(super) proof fn editor_at(&self,archive:&I)
        requires self.native_receipts(), crate::native_commit::retains(&self.actor(),archive),
            publication::owner_operands(self.events()), self.events().len()>2,
        ensures self.events()[2] matches Event::Edit(file,size,editor,Ok(r)) ==>
            self.events()[1] matches Event::Stat(f,Ok(entry)) ==> f==file && entry.version.size==size ==>
                invocation(archive,editor,file,entry.version,r),
    {
        self.observed_at(1);
        self.observed_at(2);
        if let Event::Edit(file,size,editor,Ok(r))=self.events()[2] {
            let cut = self.receipts@[2];
            let from = cursor(self.begin(),self.receipts@,2);
            let prior = cursor(self.begin(),self.receipts@,1);
            assert(slot_step(&self.io.kernel,prior,self.receipts@[1]));
            assert(self.io.kernel.history()[from-1]==self.last(1));
            let at=cut.editor->Some_0;
            assert(edit_observed(self.io.abi,self.prefix(2),self.prefix(3),file,size,editor,Some(at),Ok(r)));
            assert(slot_step(&self.io.kernel,from,cut));
            reveal(slot_step);
            assert(self.receipts@[0].end == prior);
            self.observed_at(0);
            assert(slot_step(&self.io.kernel,self.begin(),self.receipts@[0]));
            assert(self.begin() < prior && self.io.kernel.history()[prior-1] == self.last(0));
            assert(has_slot(self.io.kernel.slots_at(from),file.descriptor));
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

    spec fn description(&self, fd:i32, opening:int) -> int {
        self.io.kernel.slots_at(self.receipts@[opening].end)[fd as u32].descriptor.description
    }

    spec fn live(&self, fd:i32, opening:int) -> bool {
        let born = self.receipts@[opening].end;
        &&& 0 <= opening < self.receipts@.len()
        &&& born <= self.end()
        &&& forall|i:int| born <= i <= self.end() ==>
            borrowed(#[trigger] self.io.kernel.slots_at(i),fd,self.description(fd,opening))
    }

    spec fn acquisition(&self, fd:i32, index:int) -> bool {
        match self.events()[index] {
            Event::Open(_,Ok(file)) | Event::Parent(_,Ok(file)) => file.descriptor == fd,
            _ => false,
        }
    }

    #[verifier::spinoff_prover]
    proof fn allocated_at(&self, fd:i32, index:int)
        requires self.native_receipts(), 0 <= index < self.events().len(), self.acquisition(fd,index),
        ensures ({
            let raw = &self.io.kernel;
            let from = cursor(self.begin(),self.receipts@,index);
            let to = self.receipts@[index].end;
            allocated(raw.slots_at(from),raw.slots_at(to),self.last(index).0,Reply::Opened(fd))
        }),
    {
        let raw = &self.io.kernel;
        let from = cursor(self.begin(),self.receipts@,index);
        let to = self.receipts@[index].end;
        self.observed_at(index);
        assert(from < to && raw.history()[to-1] == self.last(index));
        assert(self.last(index).1 == Reply::Opened(fd));
        assert(slot_step(raw,from,self.receipts@[index]));
        reveal(slot_step);
    }

    proof fn cursor_ordered(&self, first:int, last:int)
        requires self.native_receipts(), 0 <= first <= last <= self.receipts@.len(),
        ensures cursor(self.begin(),self.receipts@,first) <= cursor(self.begin(),self.receipts@,last),
        decreases last-first,
    {
        if first < last {
            self.observed_at(last-1);
            self.cursor_ordered(first,last-1);
        }
    }

    // The per-call receipt supplies the frame for every intermediate kernel cut.
    // Compose these frames from the owner's acquisition cut to the final body event.
    #[verifier::spinoff_prover]
    #[verifier::rlimit(100)]
    proof fn owner_present(&self, fd:i32, opening:int, count:int, cut:int)
        requires self.native_receipts(), publication::owner_operands(self.events()),
            0 <= opening < count <= self.events().len(), opening == 0 || opening == 5,
            self.acquisition(fd,opening), self.receipts@[opening].end <= cut <= cursor(self.begin(),self.receipts@,count),
        ensures borrowed(self.io.kernel.slots_at(cut),fd,self.description(fd,opening)),
        decreases count,
    {
        let raw = &self.io.kernel;
        let last = count-1;
        let from = cursor(self.begin(),self.receipts@,last);
        if last == opening {
            self.allocated_at(fd,opening);
            assert(cut == self.receipts@[opening].end);
        } else if cut <= from {
            self.owner_present(fd,opening,last,cut);
        } else {
            self.cursor_ordered(opening+1,last);
            self.owner_present(fd,opening,last,from);
            self.observed_at(last);
            let receipt = self.receipts@[last];
            if let Event::Edit(file,..) = receipt.event {
                assert(self.events()[last] == receipt.event);
                assert(self.events()[0] is Open);
                assert(last == 2 && opening == 0 && file.descriptor == fd);
            }
            keeps_original(raw,from,receipt,fd,self.description(fd,opening));
        }
    }

    proof fn owner_live(&self, fd:i32, opening:int)
        requires self.native_receipts(), publication::owner_operands(self.events()),
            0 <= opening < self.events().len(), opening == 0 || opening == 5, self.acquisition(fd,opening),
        ensures self.live(fd,opening),
    {
        let count = self.events().len() as int;
        assert forall|i:int| self.receipts@[opening].end <= i <= self.end()
            implies borrowed(#[trigger] self.io.kernel.slots_at(i),fd,self.description(fd,opening)) by {
            self.owner_present(fd,opening,count,i);
        }
    }

    pub(super) closed spec fn publication_descriptors(&self) -> bool {
        let log = self.events();
        let slots_at_return = self.io.kernel.slots_at(self.retirement_cut());
        &&& self.retired() && self.releases() == publication::released(log)
        &&& (log.len() > 0 ==> (log[0] matches Event::Open(_,Ok(file)) ==>
            self.live(file.descriptor,0) && !has_slot(slots_at_return,file.descriptor)))
        &&& (log.len() > 5 ==> (log[5] matches Event::Parent(_,Ok(dir)) ==>
            self.live(dir.descriptor,5) && !has_slot(slots_at_return,dir.descriptor)
                && (log[0] matches Event::Open(_,Ok(file)) && file.descriptor != dir.descriptor
                    && self.description(file.descriptor,0) != self.description(dir.descriptor,5))))
    }

    proof fn observed_release(&self, file:File, index:int)
        requires self.retired(), 0 <= index < self.releases().len(), self.releases()[index] == file,
        ensures ({
            let raw = &self.io.kernel;
            let at = self.end()+index;
            released(raw.slots_at(at),raw.slots_at(at+1),file.descriptor,raw.history()[at].1)
        }),
    {
        let suffix = self.io.kernel.history().skip(self.end());
        assert(suffix[index] == self.io.kernel.history()[self.end()+index]);
    }

    #[verifier::spinoff_prover]
    proof fn distinct_at_parent_open(&self, file:File, dir:File)
        requires self.native_receipts(), publication::owner_operands(self.events()),
            self.events().len() > 5, self.events()[0] matches Event::Open(_,Ok(owner)) && owner == file,
            self.events()[5] matches Event::Parent(_,Ok(owner)) && owner == dir,
        ensures file.descriptor != dir.descriptor
            && self.description(file.descriptor,0) != self.description(dir.descriptor,5),
    {
        let raw = &self.io.kernel;
        let from = cursor(self.begin(),self.receipts@,5);
        let to = self.receipts@[5].end;
        let description = self.description(file.descriptor,0);
        self.owner_present(file.descriptor,0,5,from);
        self.allocated_at(dir.descriptor,5);
        crate::native_commit::new_open_is_distinct(raw.slots_at(from),raw.slots_at(to),
            self.last(5).0,dir.descriptor,file.descriptor,description);
    }

    #[verifier::spinoff_prover]
    #[verifier::rlimit(100)]
    pub(super) proof fn prove_publication_descriptors(&self)
        requires self.retired(), publication::owner_operands(self.events()),
            self.releases() == publication::released(self.events()),
        ensures self.publication_descriptors(),
    {
        let log = self.events();
        let raw = &self.io.kernel;
        let last = self.retirement_cut();
        let end = self.end();
        assert(last == end+self.releases().len());
        if log.len() > 5 {
            assert(log[1] is Stat);
            assert(log[0] matches Event::Open(_,Ok(_)));
        }
        if let (true,Event::Open(_,Ok(file))) = (log.len() > 0,log[0]) {
            let fd = file.descriptor;
            self.owner_live(fd,0);
            match (log.len() > 5,log[5]) {
                (true,Event::Parent(_,Ok(dir))) => {
                    self.owner_live(dir.descriptor,5);
                    self.distinct_at_parent_open(file,dir);
                    assert(self.releases() =~= seq![dir,file]);
                    self.observed_release(dir,0);
                    assert(borrowed(raw.slots_at(end+1),fd,self.description(fd,0)));
                    self.observed_release(file,1);
                    assert(!has_slot(raw.slots_at(last),dir.descriptor));
                },
                _ => {
                    assert(self.releases() =~= seq![file]);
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
        requires before.active(), self.target == before.target, self.io.abi == before.io.abi,
            self.start == before.start, self.sealed == before.sealed,
            self.receipts@ == before.receipts@.push(receipt), receipt.end == self.io.kernel.history().len(),
            observed(self.io.abi,before.io.kernel.history(),self.io.kernel.history(),receipt),
            carries_slots(&before.io.kernel,&self.io.kernel),
            slot_step(&self.io.kernel,before.io.kernel.history().len() as int,receipt),
        ensures self.active(), self.scope() == before.scope(),
            self.events() == before.events().push(receipt.event),
    {
        let (old,new) = (&before.io.kernel,&self.io.kernel);
        assert(new.history().take(old.history().len() as int) =~= old.history());
        assert(new.history().take(receipt.end) =~= new.history());
        append_receipt(old,new,self.io.abi,self.begin(),before.receipts@,receipt);
        crate::native_commit::retain(&self.start@,old,new);
        let event = receipt.event;
        assert(self.events() =~= before.events().push(event));

    }

    pub(super) closed spec fn archived_on(&self,actor:&I) -> bool {
        self.publication_descriptors() && crate::native_commit::retains(&self.actor(),actor)
    }

    pub(super) proof fn archive(&self,actor:&I)
        requires self.publication_descriptors(), crate::native_commit::retains(&self.actor(),actor),
        ensures self.archived_on(actor),
    {}

    pub(super) closed spec fn actor(&self) -> I { self.io.kernel }

    pub(super) closed spec fn slot_at_retirement(&self) -> Slots {
        self.io.kernel.slots_at(self.retirement_cut())
    }

    pub(super) proof fn retirement_slots(&self) where I:Physical
        requires self.retired(),
        ensures self.slot_at_retirement() == self.actor().slots(),
    {
        self.io.kernel.slots_at_current_cut();
    }

    pub(super) closed spec fn libc_target(&self) -> Target { self.target }

    pub(super) proof fn scope_target(&self)
        ensures self.scope().0 == self.libc_target(),
    {}

    pub(super) fn into_actor(self) -> (r:(I,Target))
        ensures r == (self.actor(),self.libc_target()),
    { (self.io.kernel,self.target) }

    pub(super) fn new(io:I, target:Target) -> (r:Self)
        ensures r.events().len() == 0, r.active(), r.actor() == io, r.libc_target() == target,
            r.scope() == Self::start_scope(&io,target),
    {
        let ghost begin = io.history().len() as int;
        let abi = architecture(target);
        let result = Self { io: Inspect { kernel: io, abi, begin: Ghost(begin) }, target,
            sealed: Ghost(false), start: Ghost(io), receipts: Ghost(Seq::empty()) };
        result

    }
}
}

verus! {
impl<I:NativeIo,P:PublicationPath,C:Editor<Io=I>> Publication<P,File,C,Error> for Native<I,P,C> {
    type Scope = (Target,I);

    closed spec fn scope(&self) -> Self::Scope { (self.target,self.start@) }

    closed spec fn events(&self) -> Seq<Report<P,C>> {
        receipt_events(self.receipts@)
    }

    closed spec fn active(&self) -> bool {
        self.releasing() && self.end() == self.io.kernel.history().len()
    }

    closed spec fn releasing(&self) -> bool {
        self.returned_calls() && !self.sealed@
    }

    closed spec fn retired(&self) -> bool {
        self.returned_calls() && self.sealed@
    }

    closed spec fn releases(&self) -> Seq<File> {
        self.io.kernel.history().skip(self.end()).map_values(|item:(Call,Reply)|
            File { descriptor: item.0->Close_1 })
    }

    fn seal(&mut self) {
        proof { self.sealed = Ghost(true); }
    }

    fn retire(&mut self, file:File) {
        let ghost before = *self;
        let ghost fd = file.descriptor;
        let reply = retire_file(&mut self.io.kernel,self.io.abi,file);
        proof {
            let old = &before.io.kernel;
            let new = &self.io.kernel;
            let end = before.end();
            let cut = old.history().len() as int;
            crate::native_commit::retain(&self.start@,old,new);
            retain_receipts(old,new,self.io.abi,self.begin(),self.receipts@);
            assert(close_from(new,self.io.abi,end)) by {
                assert forall|i:int| end <= i < new.history().len() implies {
                    let (call,reply) = #[trigger] new.history()[i];
                    let fd = call->Close_1;
                    call==close_call(self.io.abi,fd) && released(new.slots_at(i),new.slots_at(i+1),fd,reply)
                } by {
                    if i < cut {
                        assert(new.history()[i] == old.history()[i]);
                        assert(new.slots_at(i) == old.slots_at(i));
                        assert(new.slots_at(i+1) == old.slots_at(i+1));
                    }
                }
            }
            assert(new.history().skip(end) =~= old.history().skip(end).push((close_call(self.io.abi,fd),unit_word(reply))));
            assert(self.releases() =~= before.releases().push(File { descriptor: fd }));
        }
    }

    #[verifier::spinoff_prover]
    fn open(&mut self, path:&P) -> (r:Result<File,Error>) {
        let bytes = path.as_bytes();
        let valid = safe_string(bytes);
        observe_call!(self, answer = if valid {
            os(open_output(&mut self.io.kernel,self.io.abi,bytes))
        } else { Err(Error::Os(22)) },
            Event::Open(*path,answer), None)
    }

    fn stat(&mut self, file:&File) -> (r:Result<Entry,Error>) {
        observe_call!(self, answer = os(entry_from_file(&mut self.io.kernel,self.io.abi,file)),
            Event::Stat(*file,answer), None)
    }

    fn edit(&mut self, file:&File, size:u64, edit:C) -> (r:EditResult) {
        let mut cut = Ghost(None);
        observe_call!(self, answer = {
            let abi = self.io.abi;
            let io = &mut self.io;
            checked_edit(io,abi,file,size,edit,&mut cut)
        }, Event::Edit(*file,size,edit,answer), cut.view())
    }

    fn sync(&mut self, file:&File) -> (r:Result<(),Error>) {
        observe_call!(self, answer = os(self.io.kernel.sync_all(self.target,file.descriptor)),
            Event::Sync(*file,answer), None)
    }

    fn lookup(&mut self, path:&P) -> (r:Lookup<Entry,Error>) {
        let bytes = path.as_bytes();
        let valid = safe_string(bytes);
        observe_call!(self, answer = if valid {
            lookup_os(lookup(entry_at(&mut self.io.kernel,self.io.abi,-100,bytes)))
        } else { Lookup::Failed(Error::Os(22)) },
            Event::Lookup(*path,answer), None)
    }

    fn parent(&mut self, path:&[u8]) -> (r:Result<File,Error>) {
        let valid = safe_string(path);
        let ghost asked = path@;
        observe_call!(self, answer = if valid {
            os(parent(&mut self.io.kernel,self.io.abi,path))
        } else { Err(Error::Os(22)) },
            Event::Parent(asked,answer), None)
    }

    fn destination(&mut self, parent:&File, name:&[u8]) -> (r:Lookup<bool,Error>) {
        let valid = safe_string(name);
        let ghost asked = name@;
        observe_call!(self, answer = if valid {
            lookup_os(lookup(entry_at(&mut self.io.kernel,self.io.abi,parent.descriptor,name).map(Entry::is_regular)))
        } else { Lookup::Failed(Error::Os(22)) },
            Event::Destination(*parent,asked,answer), None)
    }

    fn rename(&mut self, from:&P, parent:&File, name:&[u8], exclusive:bool) -> (r:Result<(),Error>) {
        let path = from.as_bytes();
        let ghost asked = name@;
        observe_call!(self, answer = if safe_string(path) && safe_string(name) {
            os(rename(&mut self.io.kernel,self.io.abi,path,parent,name,exclusive))
        } else { Err(Error::Os(22)) }, Event::Rename(*from,*parent,asked,exclusive,answer), None)
    }
}
}
