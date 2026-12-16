//! Relate each staged publication operation to its native Linux observations.

use crate::artifact_admission::{self as admission, Inspection};
use crate::file_identity::{Entry, Version};
use crate::native_artifact::{APPEND, Error, F_GETFL, admission_error, rejected};
use crate::native_commit::{
    Abi, Call, File, Observations, Reply, allocated, architecture, arm, borrowed, carries_slots,
    carry_slots, current_slots, directory, errno, finished, open_nonblocking, opening, parent,
    released, rename, rename_call, sync, sync_call, unchanged_slots, unit_word, x86,
};
use crate::native_direct_output::{
    PathIo, close_call, direct_open, entry_at, entry_from_file, entry_reply, entry_value, fstat,
    not_found, regular_mode, retire_file, stat_at, stat_fd, statat,
};
use crate::native_directory::{Physical, Slots, has_slot};
use crate::native_fcntl::{self, Target};
use crate::native_metadata::{describes, sampled};
use crate::native_reservation::TempDir;
use crate::path_coordinates::{coordinates, same_name, split_output};
use crate::publication::{self, Event, Lookup, Publication, PublicationPath, RenameMode};
use crate::reservation::Reserved;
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

fn regular_at<I:PathIo>(io:&mut I,abi:Abi,parent:i32,path:&[u8]) -> (r:Result<bool,i32>)
    requires !path@.contains(0u8),
    ensures final(io).history() == old(io).history().push(
        (stat_at(abi,parent,path@,256),final(io).history().last().1)),
        r == regular(final(io).history().last().1),
        final(io).history().last().1 is Metadata || final(io).history().last().1 is Error,
        unchanged_slots(old(io),final(io)),
{
    let nofollow = match abi { Abi::Arm => arm::AT_SYMLINK_NOFOLLOW, Abi::X86 => x86::AT_SYMLINK_NOFOLLOW };
    let stat = statat(io,abi,parent,path,nofollow)?;
    Ok(regular_mode(stat.mode))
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
    lookup(regular_at(io,abi,cwd,path))
}

fn destination<I:PathIo>(io:&mut I,abi:Abi,parent:&File,name:&[u8]) -> (r:Lookup<bool,i32>)
    requires !name@.contains(0u8),
    ensures examined(abi,parent.descriptor,name@,r,old(io).history(),final(io).history()),
        unchanged_slots(old(io),final(io)),
{
    lookup(regular_at(io,abi,parent.descriptor,name))
}

fn staged_open<I:PathIo>(io:&mut I, abi:Abi, path:&[u8]) -> (r:Result<File,i32>)
    requires !path@.contains(0u8),
    ensures finished(direct_open(abi,path@),old(io).history(),final(io).history(),file_reply(r)),
        opening(old(io),final(io),direct_open(abi,path@),file_reply(r)),
{
    let (rdwr,nofollow,noctty) = match abi {
        Abi::Arm => (arm::O_RDWR,arm::O_NOFOLLOW,arm::O_NOCTTY),
        Abi::X86 => (x86::O_RDWR,x86::O_NOFOLLOW,x86::O_NOCTTY),
    };
    let ghost arm = abi is Arm;
    assert(((((rdwr | nofollow) | noctty) | 0o2004000u32)
        | (if arm { 0o400000u32 } else { 0o100000u32 })) == 0o2504402) by (bit_vector)
        requires rdwr == 2, noctty == 0o400,
            nofollow == (if arm { 0o100000u32 } else { 0o400000u32 });
    open_nonblocking(io,abi,path,rdwr | nofollow | noctty)
}

spec fn file_reply(r:Result<File,i32>) -> Reply {
    match r {
        Ok(file) => Reply::Opened(file.descriptor),
        Err(e) => Reply::Error(e),
    }
}

fn staged_stat<I:PathIo>(io:&mut I,abi:Abi,file:&File) -> (r:Result<Entry,i32>)
    ensures final(io).history() == old(io).history().push(
        (stat_fd(abi,file.descriptor),final(io).history().last().1)),
        entry_reply(r,final(io).history().last().1),
        sampled::<I>(current_slots(old(io)),final(io).history().last()),
        unchanged_slots(old(io),final(io)),
{
    entry_from_file(io,abi,file)
}

fn staged_lookup<I:PathIo>(io:&mut I,abi:Abi,path:&[u8]) -> (r:Lookup<Entry,i32>)
    requires !path@.contains(0u8),
    ensures final(io).history() == old(io).history().push(
        (stat_at(abi,-100i32,path@,256),final(io).history().last().1)),
        final(io).history().last().1 is Metadata || final(io).history().last().1 is Error,
        r == looked_up(entry(final(io).history().last().1)),
        unchanged_slots(old(io),final(io)),
{
    lookup(entry_at(io,abi,path))
}

}

macro_rules! observe_call {
    ($io:ident, $answer:ident = $body:expr, $event:expr, $editor:expr $(, $owned:ident)?) => {{
        proof_decl! { let ghost previous = *$io; }
        let $answer = $body;
        $(
            if let Ok(file) = &$answer {
                $io.$owned = Some(Owner { fd: file.descriptor, position: verus_exec_expr!(Ghost(previous.events().len() as int)) });
            }
        )?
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

pub(super) trait NativePath: PublicationPath {
    fn as_bytes(&self) -> (r:&[u8])
        ensures r@ == self.bytes();
}

pub(super) struct OutputPath { bytes: Vec<u8> }

impl OutputPath {
    #[verifier::type_invariant]
    spec fn admitted(&self) -> bool { same_name(self.bytes@,self.bytes@) }
}

impl PublicationPath for OutputPath {
    closed spec fn bytes(&self) -> Seq<u8> { self.bytes@ }

    closed spec fn parts(bytes:Seq<u8>) -> Option<(Seq<u8>,Seq<u8>)> {
        if same_name(bytes,bytes) { Some(coordinates(bytes)) } else { None }
    }

    fn split(&self) -> Option<(&[u8],&[u8])> {
        proof { use_type_invariant(self); }
        split_output(self.bytes.as_slice(),Ghost(self.bytes@))
    }
}

impl NativePath for OutputPath {
    fn as_bytes(&self) -> &[u8] { self.bytes.as_slice() }
}

pub(super) open spec fn same_output_paths(
    stage:Reserved<Vec<u8>,TempDir>,view:Reserved<OutputPath,TempDir>,
) -> bool {
    &&& view.destination.bytes() == stage.destination@
    &&& view.staged.bytes() == stage.staged@
    &&& OutputPath::parts(view.destination.bytes()) == Some(coordinates(stage.destination@))
    &&& OutputPath::parts(view.staged.bytes()) == Some(coordinates(stage.staged@))
    &&& view.mode == stage.mode && view._directory == stage._directory
}

pub(super) fn output_paths(stage:Reserved<Vec<u8>,TempDir>) -> (r:Reserved<OutputPath,TempDir>)
    requires same_name(stage.destination@,stage.destination@), same_name(stage.staged@,stage.staged@),
    ensures same_output_paths(stage,r),
{
    Reserved {
        destination: OutputPath { bytes:stage.destination },
        staged: OutputPath { bytes:stage.staged },
        mode: stage.mode,
        _directory: stage._directory,
    }
}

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

    fn invoke(self, io:&mut Self::Io, file:&File, size:u64, checked:Ghost<(Abi,Self::Io)>) -> (r:Result<(),Error>)
        requires admitted(&checked@.1,old(io),checked@.0,*file,size,Ok(size)),
        ensures old(io).history().is_prefix_of(final(io).history()),
            self.performed(old(io),final(io).history(),*file,size,r),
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
        _ => admission::Observation::Editor(File { descriptor: -1i32 },0),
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
    abi:Abi,before:History,after:History,file:File,size:u64,editor:C,called:Option<C::Io>,r:EditResult,
) -> bool {
    match r {
        Err(error) => called is None && exists|cause:admission::Rejection<Error>|
            #[trigger] admission::admitted(preparation(abi,before,after),file,Some(size),Err(cause))
                && rejected(cause) == error,
        Ok(reply) => called matches Some(at) && before.is_prefix_of(at.history()) && at.history().is_prefix_of(after)
            && admission::admitted(preparation(abi,before,at.history()),file,Some(size),Ok(size))
            && editor.performed(&at,after,file,size,reply),
    }
}

fn checked_edit<I:NativeIo,C:Editor<Io=I>>(
    io:&mut Inspect<I>, abi:Abi, file:&File, expected:u64, editor:C, called:&mut Ghost<Option<I>>,
) -> (r:EditResult)
    requires old(called)@ is None, old(io).abi == abi,
    ensures final(io).abi == abi, old(io).kernel.history().is_prefix_of(final(io).kernel.history()),
        edit_observed(abi,old(io).kernel.history(),final(io).kernel.history(),*file,expected,editor,final(called)@,r),
        final(called)@ matches Some(at) ==> current_slots(&at)==current_slots(&old(io).kernel)
            && crate::native_commit::retains(&at,&final(io).kernel),
        retains(&old(io).kernel,&final(io).kernel,file.descriptor),
{
    let ghost baseline = io.kernel;
    let verified = Ghost((abi,baseline));
    let size = admit_native(io,abi,file,expected).map_err(admission_error)?;
    let ghost prepared = io.kernel;
    *called = Ghost(Some(prepared));
    let reply = editor.invoke(&mut io.kernel,file,size,verified);
    proof { retained_after_preparation(&baseline,&prepared,&io.kernel,file.descriptor); }
    Ok(reply)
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
    let mut called = Ghost(None);
    let reply = checked_edit(&mut io,abi,file,size,editor,&mut called);
    (io.kernel,reply,called)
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
// locates the Linux evidence, including retries and any callback effects.
struct Receipt<P,C:Editor> {
    end: int,
    event: Report<P,C>,
    editor: Option<C::Io>,
}

spec fn receipt_events<P,C:Editor>(receipts:Seq<Receipt<P,C>>) -> Seq<Report<P,C>> {
    receipts.map_values(|receipt:Receipt<P,C>| receipt.event)
}

spec fn invalid<P:NativePath,C>(event:Report<P,C>) -> bool {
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

spec fn observed<P:NativePath,C:Editor>(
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

spec fn owner_return<P,C>(event:Report<P,C>,parent:bool) -> Option<i32> {
    if parent {
        match event { Event::Parent(_,Ok(file)) => Some(file.descriptor), _ => None }
    } else {
        match event { Event::Open(_,Ok(file)) => Some(file.descriptor), _ => None }
    }
}

#[derive(Clone, Copy)]
struct Owner { fd:i32, position:Ghost<int> }

spec fn tracks<P,C>(log:Seq<Report<P,C>>, owner:Option<Owner>, parent:bool) -> bool {
    &&& owner matches Some(o) ==> 0 <= o.position@ < log.len() &&
        owner_return(log[o.position@],parent) == Some(o.fd)
    &&& forall|i:int| 0 <= i < log.len() &&
        (owner is None || i > owner.unwrap().position@) ==>
            owner_return(#[trigger] log[i],parent) is None
}

spec fn next_owner<P,C>(log:Seq<Report<P,C>>,event:Report<P,C>,before:Option<Owner>,parent:bool) -> Option<Owner> {
    match owner_return(event,parent) {
        None => before,
        Some(fd) => Some(Owner { fd, position: Ghost(log.len() as int) }),
    }
}

proof fn track_append<P,C>(log:Seq<Report<P,C>>, event:Report<P,C>, before:Option<Owner>, after:Option<Owner>, parent:bool)
    requires tracks(log,before,parent), after == next_owner(log,event,before,parent),
    ensures tracks(log.push(event),after,parent),
{
    let next = log.push(event);
    assert forall|i:int| 0 <= i < next.len() && (after is None || i > after.unwrap().position@)
        implies owner_return(#[trigger] next[i],parent) is None by {
        if i < log.len() { assert(next[i] == log[i]); }
    }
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

spec fn evidenced<I:Observations,P:NativePath,C:Editor>(io:&I,abi:Abi,from:int,receipt:Receipt<P,C>) -> bool {
    observed(abi,io.history().take(from),io.history().take(receipt.end),receipt)
        && slot_step(io,from,receipt)
}

spec fn journal<I:Observations,P:NativePath,C:Editor>(io:&I,abi:Abi,start:int,receipts:Seq<Receipt<P,C>>) -> bool {
    let end = cursor(start,receipts,receipts.len() as int);
    &&& 0 <= start <= end <= io.history().len()
    &&& forall|i:int| 0 <= i < receipts.len() ==> {
        let receipt = #[trigger] receipts[i];
        let from = cursor(start,receipts,i);
        &&& start <= from <= receipt.end <= end
        &&& evidenced(io,abi,from,receipt)
    }
}

proof fn carry_receipt<I:Observations,P:NativePath,C:Editor>(old:&I,new:&I,abi:Abi,from:int,receipt:Receipt<P,C>)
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

proof fn acquisition_at<P,C>(log:Seq<Report<P,C>>, owner:Option<Owner>, parent:bool)
    requires tracks(log,owner,parent), publication::owner_operands(log),
    ensures
        owner matches Some(o) ==> o.position@ == if parent { 5int } else { 0int },
        owner is Some == (log.len() > (if parent { 5int } else { 0int })
            && owner_return(log[if parent { 5int } else { 0int }],parent) is Some),
{
    if let Some(o) = owner {
        let at = o.position@;
        assert(owner_return(log[at],parent) is Some);
    } else {
        let at = if parent { 5int } else { 0int };
        if at < log.len() {
            assert(owner_return(log[at],parent) is None);
        }
    }
}

proof fn append_receipt<I:Observations,P:NativePath,C:Editor>(old:&I,new:&I,abi:Abi,start:int,prior:Seq<Receipt<P,C>>,receipt:Receipt<P,C>)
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

spec fn close_at(begin:int,owner:Option<Owner>) -> int {
    if owner is Some { begin+1 } else { begin }
}

spec fn close_observed<I:Observations>(io:&I,abi:Abi,begin:int,owner:Option<Owner>) -> bool {
    match owner {
        None => true,
        Some(o) => {
            let (call,reply) = io.history()[begin];
            call == close_call(abi,o.fd) && released(io.slots_at(begin),io.slots_at(begin+1),o.fd,reply)
        },
    }
}

fn close_owner<I:NativeIo>(io:&mut I,target:Target,owner:Option<Owner>)
    ensures old(io).history().is_prefix_of(final(io).history()), carries_slots(old(io),final(io)),
        final(io).history().len() == close_at(old(io).history().len() as int,owner),
        close_observed(final(io),target.abi(),old(io).history().len() as int,owner),
{
    if let Some(o) = owner {
        let ghost baseline = *io;
        retire_file(io,target,File { descriptor: o.fd });
        proof {
            let at = baseline.history().len() as int;
            assert(io.slots_at(at) == baseline.slots_at(at));
        }
    }
}

proof fn carry_close_observation<I:Observations>(before:&I, after:&I,abi:Abi,begin:int,owner:Option<Owner>)
    requires before.history().is_prefix_of(after.history()), carries_slots(before,after),
        close_at(begin,owner) <= before.history().len(), 0 <= begin,
        close_observed(before,abi,begin,owner),
    ensures close_observed(after,abi,begin,owner),
{
    if owner is Some {
        assert(before.history()[begin] == after.history()[begin]);
        assert(before.slots_at(begin) == after.slots_at(begin));
        assert(before.slots_at(begin+1) == after.slots_at(begin+1));
    }
}

proof fn retain_receipts<I:Observations,P:NativePath,C:Editor>(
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
pub(super) struct Native<I:NativeIo,P:NativePath,C:Editor<Io=I>> {
    io: Inspect<I>,
    target: Target,
    staged: Option<Owner>,
    parent: Option<Owner>,
    sealed: Ghost<bool>,
    start: Ghost<int>,
    receipts: Ghost<Seq<Receipt<P,C>>>,
}

impl<I:NativeIo,P:NativePath,C:Editor<Io=I>> Native<I,P,C> {
    spec fn end(&self) -> int { cursor(self.start@,self.receipts@,self.receipts@.len() as int) }

    pub(super) closed spec fn native_receipts(&self) -> bool {
        journal(&self.io.kernel,self.io.abi,self.start@,self.receipts@)
    }

    spec fn owner_tracking(&self) -> bool {
        &&& tracks(self.events(),self.staged,false)
        &&& tracks(self.events(),self.parent,true)
    }

    pub(super) closed spec fn retirement_cut(&self) -> int {
        close_at(close_at(self.end(),self.parent),self.staged)
    }

    spec fn retirement(&self) -> bool {
        let raw = &self.io.kernel;
        let middle = close_at(self.end(),self.parent);
        &&& self.sealed@
        &&& self.retirement_cut() <= raw.history().len()
        &&& close_observed(raw,self.io.abi,self.end(),self.parent)
        &&& close_observed(raw,self.io.abi,middle,self.staged)
    }

    pub(super) closed spec fn continued(&self, before:&Self) -> bool {
        &&& self.io.abi == before.io.abi && self.target == before.target
        &&& self.start == before.start && self.receipts == before.receipts
        &&& self.parent == before.parent && self.staged == before.staged
        &&& self.sealed == before.sealed
        &&& before.io.kernel.history().is_prefix_of(self.io.kernel.history())
        &&& carries_slots(&before.io.kernel,&self.io.kernel)
    }

    pub(super) proof fn prove_native_receipts(&self)
        requires self.retired(),
        ensures self.native_receipts(),
    {}

    spec fn prefix(&self, i:int) -> History {
        self.io.kernel.history().take(cursor(self.start@,self.receipts@,i))
    }

    spec fn last(&self, i:int) -> (Call,Reply) { self.prefix(i+1).last() }

    pub(super) closed spec fn native_commit(&self, staged:P, dest:P, mode:RenameMode) -> bool {
        let log = self.events();
        log.len() >= 7 ==> (P::parts(dest.bytes()) matches Some((path,name))
            && log[5] matches Event::Parent(_,Ok(file)) && {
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
            self.events()[i] == self.receipts@[i].event,
            self.start@ <= cursor(self.start@,self.receipts@,i) <= self.receipts@[i].end <= self.end(),
    {}

    pub(super) proof fn editor_at(&self,archive:&I)
        requires self.native_receipts(), self.publication_descriptors(), crate::native_commit::retains(&self.actor(),archive),
            publication::owner_operands(self.events()), self.events().len()>2,
        ensures self.events()[2] matches Event::Edit(file,size,editor,Ok(r)) ==>
            self.events()[1] matches Event::Stat(f,Ok(entry)) ==> f==file && entry.version.size==size ==>
                invocation(archive,editor,file,entry.version,r),
    {
        self.observed_at(1);
        self.observed_at(2);
        if let Event::Edit(file,size,editor,Ok(r))=self.events()[2] {
            let cut = self.receipts@[2];
            let from = cursor(self.start@,self.receipts@,2);
            let prior = cursor(self.start@,self.receipts@,1);
            assert(slot_step(&self.io.kernel,prior,self.receipts@[1]));
            assert(self.io.kernel.history()[from-1]==self.last(1));
            let at=cut.editor->Some_0;
            assert(edit_observed(self.io.abi,self.prefix(2),self.prefix(3),file,size,editor,Some(at),Ok(r)));
            assert(slot_step(&self.io.kernel,from,cut));
            reveal(slot_step);
            acquisition_at(self.events(),self.staged,false);
            self.ordered(1,2);
            assert(has_slot(self.io.kernel.slots_at(from),file.descriptor));
            assert(self.prefix(3).is_prefix_of(self.actor().history()));
            assert(self.actor().history().take(at.history().len() as int) =~= at.history());
            crate::native_commit::retain(&at,&self.actor(),archive);
            assert(archive.history().take(cut.end) =~= self.prefix(3));
        }
    }

    pub(super) proof fn prove_native_commit(&self, staged:P, dest:P, mode:RenameMode)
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

    spec fn description(&self, owner:Owner) -> int {
        self.io.kernel.slots_at(self.receipts@[owner.position@].end)[owner.fd as u32].descriptor.description
    }

    spec fn live_through(&self, owner:Owner, last:int) -> bool {
        let acquired = self.receipts@[owner.position@].end;
        let reached = cursor(self.start@,self.receipts@,last);
        &&& acquired <= reached
        &&& forall|i:int| acquired <= i <= reached ==>
            borrowed(#[trigger] self.io.kernel.slots_at(i),owner.fd,self.description(owner))
    }

    #[verifier::spinoff_prover]
    proof fn owner_opened(&self, owner:Owner, parent:bool)
        requires self.native_receipts(), self.owner_tracking(),
            (if parent { self.parent } else { self.staged }) == Some(owner),
        ensures 0 <= owner.position@ < self.receipts@.len(),
            borrowed(self.io.kernel.slots_at(self.receipts@[owner.position@].end),owner.fd,self.description(owner)),
    {
        let pos = owner.position@;
        let log = self.events();
        let cut = self.receipts@[pos];
        let raw = &self.io.kernel;
        assert(0 <= pos < log.len() && log.len() == self.receipts@.len());
        assert(owner_return(log[pos],parent) == Some(owner.fd));
        self.observed_at(pos);
        let from = cursor(self.start@,self.receipts@,pos);
        assert(cut.event is Open || cut.event is Parent);
        assert(!invalid(cut.event));
        assert(from < cut.end) by {
            assert(self.prefix(pos).len() == from && self.prefix(pos+1).len() == cut.end);
        }
        assert(self.last(pos).1 == Reply::Opened(owner.fd));
        assert(raw.history()[cut.end-1] == self.last(pos));
        assert(slot_step(raw,from,cut));
        let before = raw.slots_at(from);
        let after = raw.slots_at(cut.end);
        assert(allocated(before,after,self.last(pos).0,Reply::Opened(owner.fd))) by { reveal(slot_step); }
        assert(after == before.insert(owner.fd as u32,after[owner.fd as u32]));
    }

    proof fn owner_step(&self, owner:Owner, parent:bool, index:int)
        requires self.native_receipts(), self.owner_tracking(), publication::owner_operands(self.events()),
            (if parent { self.parent } else { self.staged }) == Some(owner),
            0 <= owner.position@ < index < self.receipts@.len(),
            borrowed(self.io.kernel.slots_at(cursor(self.start@,self.receipts@,index)),owner.fd,self.description(owner)),
        ensures forall|i:int| cursor(self.start@,self.receipts@,index) <= i <= self.receipts@[index].end ==>
            borrowed(#[trigger] self.io.kernel.slots_at(i),owner.fd,self.description(owner)),
    {
        let log = self.events();
        let cut = self.receipts@[index];
        let at = cursor(self.start@,self.receipts@,index);
        assert(slot_step(&self.io.kernel,at,cut));
        if let Event::Edit(file,..) = cut.event {
            self.observed_at(index);
            acquisition_at(log,Some(owner),parent);
            assert(log[index] is Edit);
            assert(index == 2 && !parent);
            assert(file.descriptor == owner.fd);
        }
        keeps_original(&self.io.kernel,at,cut,owner.fd,self.description(owner));
    }

    proof fn cut_order(&self,i:int)
        requires self.native_receipts(), 0 <= i < self.receipts@.len(),
        ensures self.start@ <= cursor(self.start@,self.receipts@,i) <= self.receipts@[i].end <= self.end(),
    {}

    proof fn owned_at(&self, owner:Owner, parent:bool, n:int, i:int)
        requires self.native_receipts(), self.owner_tracking(), publication::owner_operands(self.events()),
            (if parent { self.parent } else { self.staged }) == Some(owner),
            0 <= owner.position@ < n <= self.receipts@.len(),
            self.receipts@[owner.position@].end <= i <= cursor(self.start@,self.receipts@,n),
        ensures borrowed(self.io.kernel.slots_at(i),owner.fd,self.description(owner)),
        decreases n - owner.position@,
    {
        let step = n-1;
        let boundary = cursor(self.start@,self.receipts@,step);
        if step == owner.position@ {
            self.owner_opened(owner,parent);
        } else {
            self.cut_order(step);
            if i <= boundary {
                self.owned_at(owner,parent,step,i);
            } else {
                self.cut_order(owner.position@+1);
                self.ordered(owner.position@+1,step);
                self.owned_at(owner,parent,step,boundary);
                self.owner_step(owner,parent,step);
            }
        }
    }

    proof fn ordered(&self,first:int,last:int)
        requires self.native_receipts(), 0 <= first <= last <= self.receipts@.len(),
        ensures cursor(self.start@,self.receipts@,first) <= cursor(self.start@,self.receipts@,last),
        decreases last-first,
    {
        if first < last {
            self.ordered(first,last-1);
            self.cut_order(last-1);
        }
    }

    proof fn through(&self, owner:Owner, parent:bool, n:int)
        requires self.native_receipts(), self.owner_tracking(), publication::owner_operands(self.events()),
            (if parent { self.parent } else { self.staged }) == Some(owner),
            0 <= owner.position@ < n <= self.receipts@.len(),
        ensures self.live_through(owner,n),
    {
        let start = owner.position@+1;
        self.ordered(start,n);
        let first = cursor(self.start@,self.receipts@,start);
        let last = cursor(self.start@,self.receipts@,n);
        assert forall|i:int| first <= i <= last
            implies borrowed(#[trigger] self.io.kernel.slots_at(i),owner.fd,self.description(owner)) by {
            self.owned_at(owner,parent,n,i);
        }
    }

    pub(super) closed spec fn publication_descriptors(&self) -> bool {
        let slots_at_return = self.io.kernel.slots_at(self.retirement_cut());
        &&& self.native_receipts() && self.owner_tracking() && self.retirement()
        &&& self.staged matches Some(file) ==> {
            &&& self.live_through(file,self.receipts@.len() as int)
            &&& !has_slot(slots_at_return,file.fd)
        }
        &&& self.parent matches Some(parent) ==> {
            &&& self.live_through(parent,self.receipts@.len() as int)
            &&& !has_slot(slots_at_return,parent.fd)
            &&& self.staged matches Some(file) &&
                (file.fd != parent.fd && self.description(file) != self.description(parent))
        }
    }

    proof fn preserve_live(&self,before:&Self,owner:Owner)
        requires self.continued(before), before.native_receipts(),
            0 <= owner.position@ < before.receipts@.len(),
            before.live_through(owner,before.receipts@.len() as int),
        ensures self.live_through(owner,self.receipts@.len() as int),
            self.description(owner) == before.description(owner),
    {
        before.observed_at(owner.position@);
        let acquired = before.receipts@[owner.position@].end;
        assert(self.io.kernel.slots_at(acquired) == before.io.kernel.slots_at(acquired));
        assert forall|i:int| acquired <= i <= self.end() implies
            borrowed(#[trigger] self.io.kernel.slots_at(i),owner.fd,self.description(owner)) by {
            assert(self.io.kernel.slots_at(i) == before.io.kernel.slots_at(i));
        }
    }

    pub(super) proof fn preserve_publication_descriptors(&self,before:&Self)
        requires self.continued(before), before.publication_descriptors(),
        ensures self.publication_descriptors(), self.native_receipts(),
            self.events() == before.events(), self.retirement_cut() == before.retirement_cut(),
    {
        let (old,new) = (&before.io.kernel,&self.io.kernel);
        retain_receipts(old,new,self.io.abi,self.start@,self.receipts@);
        carry_close_observation(old,new,self.io.abi,self.end(),self.parent);
        carry_close_observation(old,new,self.io.abi,close_at(self.end(),self.parent),self.staged);
        assert(new.slots_at(self.retirement_cut()) == old.slots_at(before.retirement_cut()));
        if let Some(owner) = self.staged { self.preserve_live(before,owner); }
        if let Some(owner) = self.parent { self.preserve_live(before,owner); }
    }

    #[verifier::rlimit(20)]
    #[verifier::spinoff_prover]
    proof fn different_publication_owners(&self,file:Owner,parent:Owner)
        requires self.retired(), publication::owner_operands(self.events()),
            self.staged == Some(file), self.parent == Some(parent),
            file.position@ == 0, parent.position@ == 5, 5 < self.receipts@.len(),
        ensures file.fd != parent.fd, self.description(file) != self.description(parent),
    {
        self.through(file,false,5);
        self.observed_at(5);
        let raw = &self.io.kernel;
        let from = cursor(self.start@,self.receipts@,5);
        let to = self.receipts@[5].end;
        let before = raw.slots_at(from);
        let after = raw.slots_at(to);
        assert(borrowed(before,file.fd,self.description(file)));
        assert(self.receipts@[5].event is Parent && from < to && self.last(5).1 == Reply::Opened(parent.fd));
        assert(raw.history()[to-1] == self.last(5));
        assert(allocated(before,after,self.last(5).0,Reply::Opened(parent.fd))) by {
            assert(slot_step(raw,from,self.receipts@[5]));
            reveal(slot_step);
        }
        crate::native_commit::new_open_is_distinct(before,after,self.last(5).0,parent.fd,file.fd,self.description(file));
    }

    #[verifier::rlimit(35)]
    pub(super) proof fn prove_publication_descriptors(&self)
        requires self.retired(), publication::owner_operands(self.events()),
        ensures self.publication_descriptors(),
    {
        let limit = self.receipts@.len() as int;
        let log = self.events();
        let raw = &self.io.kernel;
        let end = self.end();
        acquisition_at(log,self.staged,false);
        acquisition_at(log,self.parent,true);
        if let Some(file) = self.staged {
            self.through(file,false,limit);
            assert(borrowed(raw.slots_at(end),file.fd,self.description(file)));
            if let Some(parent) = self.parent {
                self.through(parent,true,limit);
                self.different_publication_owners(file,parent);
                assert(borrowed(raw.slots_at(end),parent.fd,self.description(parent)));
            }
        } else if self.parent is Some {
            assert(log.len() > 5 && log[1] is Stat);
            assert(owner_return(log[0],false) is Some);
            assert(false);
        }
    }

    pub(super) closed spec fn start_scope(actor:&I,target:Target) -> (Target,History,Seq<Slots>) {
        let history = actor.history();
        (target,history,Seq::new(history.len()+1, |cut:int| actor.slots_at(cut)))
    }

    pub(super) proof fn retains_start(&self,actor:&I,target:Target)
        requires self.retired(), self.scope() == Self::start_scope(actor,target),
        ensures crate::native_commit::retains(actor,&self.actor()),
    {
        let raw = self.actor();
        let cut = self.start@;
        let (_,prefix,slots) = self.scope();
        assert(cut == actor.history().len());
        assert(prefix.is_prefix_of(raw.history()));
        assert forall|i:int| 0 <= i <= cut implies #[trigger] raw.slots_at(i) == actor.slots_at(i) by {
            assert(raw.slots_at(i) == slots[i] && actor.slots_at(i) == slots[i]);
        }
    }

    // Each receipt relates the driver event to its Linux calls and slots.
    proof fn record(&self,before:&Self,receipt:Receipt<P,C>)
        requires before.active(), self.target == before.target, self.io.abi == before.io.abi,
            self.start == before.start, self.sealed == before.sealed,
            self.receipts@ == before.receipts@.push(receipt), receipt.end == self.io.kernel.history().len(),
            observed(self.io.abi,before.io.kernel.history(),self.io.kernel.history(),receipt),
            carries_slots(&before.io.kernel,&self.io.kernel),
            slot_step(&self.io.kernel,before.io.kernel.history().len() as int,receipt),
            self.staged == next_owner(before.events(),receipt.event,before.staged,false),
            self.parent == next_owner(before.events(),receipt.event,before.parent,true),
        ensures self.active(), self.scope() == before.scope(),
            self.events() == before.events().push(receipt.event),
    {
        let (old,new) = (&before.io.kernel,&self.io.kernel);
        assert(new.history().take(old.history().len() as int) =~= old.history());
        assert(new.history().take(receipt.end) =~= new.history());
        append_receipt(old,new,self.io.abi,self.start@,before.receipts@,receipt);
        self.keep_scope(before);
        let event = receipt.event;
        assert(self.events() =~= before.events().push(event));
        track_append(before.events(),event,before.staged,self.staged,false);
        track_append(before.events(),event,before.parent,self.parent,true);
    }

    proof fn keep_scope(&self, before:&Self)
        requires self.start@ == before.start@, self.target == before.target,
            0 <= self.start@ <= before.io.kernel.history().len(),
            crate::native_commit::retains(&before.io.kernel,&self.io.kernel),
        ensures self.scope() == before.scope(),
    {
        let prefix = self.start@;
        let a = before.io.kernel;
        let b = self.io.kernel;
        assert(a.history().take(prefix) =~= b.history().take(prefix));
        assert(Seq::new((prefix+1) as nat,|cut:int| a.slots_at(cut)) =~=
            Seq::new((prefix+1) as nat,|cut:int| b.slots_at(cut)));
    }

    spec fn at_actor(&self,actor:I) -> Self {
        Self { io:Inspect {kernel:actor, ..self.io}, ..*self }
    }

    pub(super) closed spec fn archived_on(&self,actor:&I) -> bool {
        let after = self.at_actor(*actor);
        &&& after.publication_descriptors() && after.native_receipts()
        &&& after.events() == self.events() && after.retirement_cut() == self.retirement_cut()
        &&& after.scope() == self.scope()
    }

    pub(super) proof fn archive(&self,actor:&I)
        requires self.publication_descriptors(), crate::native_commit::retains(&self.actor(),actor),
        ensures self.archived_on(actor),
    {
        let after = self.at_actor(*actor);
        after.preserve_publication_descriptors(self);
        after.keep_scope(self);
    }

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
            staged: None, parent: None, sealed: Ghost(false), start: Ghost(begin), receipts: Ghost(Seq::empty()) };
        proof { assert(io.history().take(begin) =~= io.history()); }
        result

    }
}
}

verus! {
impl<I:NativeIo,P:NativePath,C:Editor<Io=I>> Publication<P,File,C,Error> for Native<I,P,C> {
    type Scope = (Target,History,Seq<Slots>);

    closed spec fn scope(&self) -> Self::Scope {
        let cut = self.start@;
        (self.target,self.io.kernel.history().take(cut),
            Seq::new((cut+1) as nat, |i:int| self.io.kernel.slots_at(i)))
    }

    closed spec fn events(&self) -> Seq<Report<P,C>> {
        receipt_events(self.receipts@)
    }

    closed spec fn active(&self) -> bool {
        self.native_receipts() && self.owner_tracking() && !self.sealed@ && self.end() == self.io.kernel.history().len()
            && self.target.abi() == self.io.abi
    }

    closed spec fn retired(&self) -> bool {
        self.native_receipts() && self.owner_tracking() && self.retirement()
            && self.retirement_cut() == self.io.kernel.history().len()
    }

    fn close_scope(&mut self) {
        let ghost before = *self;
        let ghost baseline = self.io.kernel;
        close_owner(&mut self.io.kernel,self.target,self.parent);
        let ghost middle = self.io.kernel;
        close_owner(&mut self.io.kernel,self.target,self.staged);
        proof {
            let after = &self.io.kernel;
            carry_slots(&baseline,&middle,after);
            carry_close_observation(&middle,after,self.io.abi,self.end(),self.parent);
            retain_receipts(&baseline,after,self.io.abi,self.start@,self.receipts@);
            self.sealed = Ghost(true);
            self.keep_scope(&before);
        }
    }

    #[verifier::spinoff_prover]
    fn open(&mut self, path:&P) -> (r:Result<File,Error>) {
        let bytes = path.as_bytes();
        let valid = safe_string(bytes);
        observe_call!(self, answer = if valid {
            os(staged_open(&mut self.io.kernel,self.io.abi,bytes))
        } else { Err(Error::Os(22)) },
            Event::Open(*path,answer), None, staged)
    }

    fn stat(&mut self, file:&File) -> (r:Result<Entry,Error>) {
        observe_call!(self, answer = os(staged_stat(&mut self.io.kernel,self.io.abi,file)),
            Event::Stat(*file,answer), None)
    }

    fn edit(&mut self, file:&File, size:u64, edit:C) -> (r:EditResult) {
        let mut called = Ghost(None);
        observe_call!(self, answer = {
            let abi = self.io.abi;
            let io = &mut self.io;
            checked_edit(io,abi,file,size,edit,&mut called)
        }, Event::Edit(*file,size,edit,answer), called.view())
    }

    fn sync(&mut self, file:&File) -> (r:Result<(),Error>) {
        observe_call!(self, answer = os(sync(&mut self.io.kernel,self.target,file)),
            Event::Sync(*file,answer), None)
    }

    fn lookup(&mut self, path:&P) -> (r:Lookup<Entry,Error>) {
        let bytes = path.as_bytes();
        let valid = safe_string(bytes);
        observe_call!(self, answer = if valid {
            lookup_os(staged_lookup(&mut self.io.kernel,self.io.abi,bytes))
        } else { Lookup::Failed(Error::Os(22)) },
            Event::Lookup(*path,answer), None)
    }

    fn parent(&mut self, path:&[u8]) -> (r:Result<File,Error>) {
        let valid = safe_string(path);
        let ghost asked = path@;
        observe_call!(self, answer = if valid {
            os(parent(&mut self.io.kernel,self.io.abi,path))
        } else { Err(Error::Os(22)) },
            Event::Parent(asked,answer), None, parent)
    }

    fn destination(&mut self, parent:&File, name:&[u8]) -> (r:Lookup<bool,Error>) {
        let valid = safe_string(name);
        let ghost asked = name@;
        observe_call!(self, answer = if valid {
            lookup_os(destination(&mut self.io.kernel,self.io.abi,parent,name))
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
