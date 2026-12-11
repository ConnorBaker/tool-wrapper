//! Relate each staged publication operation to its native Linux observations.

use crate::artifact_admission::{self as admission, Inspection};
use crate::file_identity::Entry;
use crate::native_artifact::{APPEND, Error, F_GETFL, admission_error, rejected};
use crate::native_commit::{
    Abi, Call, File, Observations, Reply, arm, directory, errno, finished, open_nonblocking,
    parent, rename, rename_call, sync, sync_call, unit_word, x86,
};
use crate::native_direct_output::{
    PathIo, direct_open, entry_at, entry_from_file, entry_of, entry_reply, entry_value, fstat,
    not_found, regular_mode, stat_at, stat_fd, statat,
};
use crate::native_fcntl;
use crate::publication::{self, Event, Lookup, Publication, PublicationPath, RenameMode};
use crate::supervised_command::safe_string;
use vstd::prelude::*;

macro_rules! pinned {
    ($file:literal) => {
        include!(concat!(env!("NATIVE_COMMIT"), "/", $file))
    };
}

verus! {
type History = Seq<(Call,Reply)>;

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
    pinned!("publication-lookup-value.rs")
}

spec fn regular(raw:Reply) -> Result<bool,i32> {
    match raw {
        Reply::Metadata(s) => Ok(s.mode & 0xf000 == 0x8000),
        Reply::Error(e) => Err(e),
        _ => arbitrary(),
    }
}

fn regular_at<I:PathIo>(io:&mut I,abi:Abi,parent:i32,path:&[u8]) -> (r:Result<bool,i32>)
    ensures if path@.contains(0u8) {
        final(io).history() == old(io).history() && r == Err(22i32)
    } else {
        &&& final(io).history() == old(io).history().push(
            (stat_at(abi,parent,path@,256),final(io).history().last().1))
        &&& r == regular(final(io).history().last().1)
        &&& (final(io).history().last().1 is Metadata || final(io).history().last().1 is Error)
    },
{
    if !safe_string(path) { return Err(22); }
    let nofollow = match abi { Abi::Arm => arm::AT_SYMLINK_NOFOLLOW, Abi::X86 => x86::AT_SYMLINK_NOFOLLOW };
    pinned!("publication-regular-at.rs")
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

pub(super) fn initial<I:PathIo>(io:&mut I,abi:Abi,path:&[u8]) -> (r:Lookup<bool,i32>)
    ensures initially_examined(abi,path@,old(io).history(),final(io).history()),
        r == initial_observation(path@,final(io).history()), path@.contains(0) ==> r == Lookup::Failed(22),
{
    let cwd = match abi { Abi::Arm => arm::AT_FDCWD, Abi::X86 => x86::AT_FDCWD };
    pinned!("publication-initial.rs")
}

fn destination<I:PathIo>(io:&mut I,abi:Abi,parent:&File,name:&[u8]) -> (r:Lookup<bool,i32>)
    requires !name@.contains(0u8),
    ensures examined(abi,parent.descriptor,name@,r,old(io).history(),final(io).history()),
{
    pinned!("publication-destination.rs")
}

fn staged_open<I:PathIo>(io:&mut I, abi:Abi, path:&[u8]) -> (r:Result<File,i32>)
    requires !path@.contains(0u8),
    ensures finished(direct_open(abi,path@),old(io).history(),final(io).history(),file_reply(r)),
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
    pinned!("publication-staged-open.rs")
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
{
    pinned!("publication-staged-stat.rs")
}

fn staged_lookup<I:PathIo>(io:&mut I,abi:Abi,path:&[u8]) -> (r:Lookup<Entry,i32>)
    requires !path@.contains(0u8),
    ensures final(io).history() == old(io).history().push(
        (stat_at(abi,-100i32,path@,256),final(io).history().last().1)),
        match r {
            Lookup::Present(v) => final(io).history().last().1 matches Reply::Metadata(s) && entry_of(v,s),
            Lookup::Missing(e) => e == 2 && final(io).history().last().1 == Reply::Error(e),
            Lookup::Failed(e) => e != 2 && final(io).history().last().1 == Reply::Error(e),
        },
{
    let seen = pinned!("publication-staged-entry.rs");
    assert(exists|r:Result<Entry,i32>| #[trigger] looked_up(r) == seen
        && entry_reply(r,io.history().last().1));
    seen
}

}

macro_rules! observe_call {
    ($io:ident, $answer:ident = $body:expr, $mark:expr) => {{
        proof_decl! { let ghost before = $io.io.kernel.history(); }
        proof! {
            if !$io.recorded() {
                $io.start = Ghost(before.len() as int);
                $io.cuts = Ghost(Seq::empty());
            }
        }
        let $answer = $body;
        proof! {
            let after = $io.io.kernel.history();
            let prior = $io.cuts@;
            let mark = $mark;
            append_cut(prior,$io.io.abi,$io.start@,before,after,mark);
            $io.cuts = Ghost(prior.push((after.len() as int,mark)));
        }
        $answer
    }};
}

verus! {

pub(super) trait NativePath: PublicationPath {
    fn as_bytes(&self) -> (r:&[u8])
        ensures r@ == self.bytes();
}

type EditResult = Result<Result<(),Error>,Error>;
type Report<P,C> = Event<P,File,C,Error>;

pub(super) trait Editor: Sized {
    type Io: NativeIo;

    spec fn performed(self, before:History, after:History, file:File, size:u64, reply:Result<(),Error>) -> bool;

    fn invoke(self, io:&mut Self::Io, file:&File, size:u64) -> (r:Result<(),Error>)
        ensures old(io).history().is_prefix_of(final(io).history()),
            self.performed(old(io).history(),final(io).history(),*file,size,r);
}

pub(super) open spec fn flags_word(raw:i64) -> Reply {
    if raw < 0 { unit_word(raw) } else { Reply::Flags(raw as u32) }
}

pub(super) trait NativeIo: PathIo {
    fn status_flags(&mut self, opcode:u32, file:&File, command:u32) -> (raw:i64)
        ensures -4095 <= raw <= u32::MAX,
            final(self).history() == old(self).history().push(
                (Call::StatusFlags(opcode,file.descriptor,command),flags_word(raw)));
}

spec fn flag_call(abi:Abi,file:File) -> Call {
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
{
    let opcode = if matches!(abi,Abi::Arm) { arm::__NR_FCNTL } else { x86::__NR_FCNTL };
    let raw = io.status_flags(opcode,file,F_GETFL);
    pinned!("decode-status-flags.rs")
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
        Call::StatFd(_,descriptor) if call == stat_fd(abi,descriptor) =>
            admission::Observation::Metadata(File { descriptor },metadata(reply)),
        Call::StatusFlags(_,descriptor,_) if call == flag_call(abi,File { descriptor }) =>
            admission::Observation::Appends(File { descriptor },appended(reply)),
        _ => admission::Observation::Editor(File { descriptor: -1i32 },0),
    }
}

spec fn inspection_history(abi:Abi, h:History) -> Seq<admission::Observation<File,Error>> {
    h.map_values(|receipt:(Call,Reply)| inspection(abi,receipt))
}

spec fn preparation(abi:Abi, before:History, after:History) -> Seq<admission::Observation<File,Error>> {
    inspection_history(abi,after).skip(before.len() as int)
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

struct Inspect<I:NativeIo> { kernel:I, abi:Abi, begin:Ghost<int> }

impl<I:NativeIo> admission::Inspection<File,Error> for Inspect<I> {
    type Frame = (Abi,int,History);
    closed spec fn frame(&self) -> Self::Frame {
        let cut = bounded_cut(self.begin@,self.kernel.history().len());
        (self.abi,cut,self.kernel.history().take(cut))
    }
    closed spec fn events(&self) -> Seq<admission::Observation<File,Error>> {
        inspection_history(self.abi,self.kernel.history())
    }

    fn metadata(&mut self, file:&File) -> (r:Result<(bool,u64),Error>) {
        let ghost before = self.kernel.history();
        let ghost cut = bounded_cut(self.begin@,before.len());
        proof { self.begin = Ghost(cut); }
        let stat = os(fstat(&mut self.kernel,self.abi,file));
        proof { inspection_appends(self.abi,before,self.kernel.history(),cut); }
        pinned!("publication-artifact-metadata.rs")
    }

    fn appends(&mut self, file:&File) -> (r:Result<bool,Error>) {
        let ghost before = self.kernel.history();
        let ghost cut = bounded_cut(self.begin@,before.len());
        proof { self.begin = Ghost(cut); }
        let (io,abi) = (&mut self.kernel,self.abi);
        let result = pinned!("publication-artifact-appends.rs");
        proof { inspection_appends(self.abi,before,self.kernel.history(),cut); }
        result
    }
}

fn admit_native<I:NativeIo>(io:&mut Inspect<I>, abi:Abi, file:&File, expected:u64)
    -> (r:Result<u64,admission::Rejection<Error>>)
    requires old(io).abi == abi,
    ensures final(io).abi == abi, old(io).kernel.history().is_prefix_of(final(io).kernel.history()),
        admission::admitted(preparation(abi,old(io).kernel.history(),final(io).kernel.history()),*file,Some(expected),r),
        r is Ok ==> r == Ok(expected),
{
    let ghost start = io.kernel.history();
    proof { io.begin = Ghost(start.len() as int); }
    let reply = admission::admit(io,file,Some(expected));
    proof {
        assert(io.frame() == (abi,start.len() as int,start));
        assert(io.kernel.history().take(start.len() as int) =~= start);
    }
    reply
}

spec fn edit_observed<C:Editor>(
    abi:Abi,before:History,after:History,file:File,size:u64,editor:C,called:Option<int>,r:EditResult,
) -> bool {
    match r {
        Err(error) => called is None && exists|cause:admission::Rejection<Error>|
            #[trigger] admission::admitted(preparation(abi,before,after),file,Some(size),Err(cause))
                && rejected(cause) == error,
        Ok(reply) => called matches Some(cut) && before.len() <= cut <= after.len()
            && admission::admitted(preparation(abi,before,after.take(cut)),file,Some(size),Ok(size))
            && editor.performed(after.take(cut),after,file,size,reply),
    }
}

fn checked_edit<I:NativeIo,C:Editor<Io=I>>(
    io:&mut Inspect<I>, abi:Abi, file:&File, expected:u64, editor:C, called:&mut Ghost<Option<int>>,
) -> (r:EditResult)
    requires old(called)@ is None, old(io).abi == abi,
    ensures final(io).abi == abi, old(io).kernel.history().is_prefix_of(final(io).kernel.history()),
        edit_observed(abi,old(io).kernel.history(),final(io).kernel.history(),*file,expected,editor,final(called)@,r),
{
    pinned!("publication-checked-edit.rs")
}

spec fn os_result<T>(r:Result<T,i32>) -> Result<T,Error> {
    match r { Ok(value) => Ok(value), Err(e) => Err(Error::Os(e)) }
}

fn os<T>(r:Result<T,i32>) -> (out:Result<T,Error>)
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
enum Lift<P,C> {
    Open(P),
    Stat,
    Edit(File,u64,C,Option<int>,EditResult),
    Sync,
    Lookup(P),
    Parent,
    Destination,
    Rename(P),
    PathRejected(Report<P,C>),
}

type Cut<P,C> = (int,Lift<P,C>);

spec fn project<P,C>(mark:Lift<P,C>, last:(Call,Reply)) -> Report<P,C> {
    let (call, reply) = last;
    match mark {
        Lift::Open(path) => Event::Open(path, os_result(opened_file(reply))),
        Lift::Stat => Event::Stat(File { descriptor: call->StatFd_1 }, os_result(entry(reply))),
        Lift::Edit(file,size,editor,_,answer) => Event::Edit(file,size,editor,answer),
        Lift::Sync => Event::Sync(File { descriptor: call->Sync_1 }, os_result(unit(reply))),
        Lift::Lookup(path) => Event::Lookup(path, os_lookup(looked_up(entry(reply)))),
        Lift::Parent => Event::Parent(call->Open_2, os_result(opened_file(reply))),
        Lift::Destination => Event::Destination(
            File { descriptor: call->StatAt_1 }, call->StatAt_2, os_lookup(looked_up(regular(reply)))),
        Lift::Rename(path) => Event::Rename(path,File { descriptor: call->Rename_3 },
            call->Rename_4, call->Rename_5 is Some, os_result(unit(reply))),
        Lift::PathRejected(answer) => answer,
    }
}

spec fn chronology<P,C>(h:History, cuts:Seq<Cut<P,C>>) -> Seq<Report<P,C>> {
    cuts.map_values(|cut:Cut<P,C>| project(cut.1,if cut.0 > 0 { h[cut.0 - 1] } else { arbitrary() }))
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

spec fn lifted<P:NativePath,C:Editor>(
    abi:Abi, before:History, after:History, mark:Lift<P,C>,
) -> bool {
    let (call,reply) = after.last();
    &&& before.is_prefix_of(after)
    &&& match mark {
        Lift::Open(path) => !path.bytes().contains(0u8)
            && finished(direct_open(abi,path.bytes()),before,after,reply)
            && (reply is Opened || reply is Error),
        Lift::Stat => after.len() > before.len() && call == stat_fd(abi,call->StatFd_1)
            && after == before.push((call,reply)) && (reply is Metadata || reply is Error),
        Lift::Edit(file,size,editor,called,r) => edit_observed(abi,before,after,file,size,editor,called,r),
        Lift::Sync => call == sync_call(abi,call->Sync_1)
            && finished(call,before,after,reply) && (reply is Done || reply is Error),
        Lift::Lookup(path) => !path.bytes().contains(0u8) && after.len() > before.len()
            && call == stat_at(abi,-100i32,path.bytes(),256)
            && after == before.push((call,reply)) && (reply is Metadata || reply is Error),
        Lift::Parent => !call->Open_2.contains(0u8)
            && finished(directory(abi,call->Open_2),before,after,reply)
            && (reply is Opened || reply is Error),
        Lift::Destination => !call->StatAt_2.contains(0u8) && after.len() > before.len()
            && call == stat_at(abi,call->StatAt_1,call->StatAt_2,256)
            && after == before.push((call,reply)) && (reply is Metadata || reply is Error),
        Lift::Rename(path) => !path.bytes().contains(0u8) && !call->Rename_4.contains(0u8)
            && after.len() > before.len() && after == before.push((call,reply))
            && call == rename_call(abi,-100i32,path.bytes(),call->Rename_3,call->Rename_4,
                if call->Rename_5 is Some { Some(1) } else { None })
            && (reply is Done || reply is Error),
        Lift::PathRejected(event) => before == after && invalid(event),
    }
}

spec fn cursor<P,C>(begin:int,cuts:Seq<Cut<P,C>>, index:int) -> int {
    if index == 0 { begin } else { cuts[index-1].0 }
}

spec fn journal<P:NativePath,C:Editor>(
    abi:Abi, history:History, begin:int, cuts:Seq<Cut<P,C>>,
) -> bool {
    &&& 0 <= begin <= history.len()
    &&& cursor(begin,cuts,cuts.len() as int) == history.len()
    &&& forall|index:int| 0 <= index < cuts.len() ==> {
        let cut = #[trigger] cuts[index];
        let from = cursor(begin,cuts,index);
        &&& begin <= from <= cut.0 <= history.len()
        &&& lifted::<P,C>(abi,history.take(from),history.take(cut.0),cut.1)
    }
}

proof fn append_cut<P:NativePath,C:Editor>(
    prior:Seq<Cut<P,C>>, abi:Abi, begin:int, before:History, after:History, mark:Lift<P,C>,
)
    requires journal::<P,C>(abi,before,begin,prior), lifted::<P,C>(abi,before,after,mark),
    ensures journal::<P,C>(abi,after,begin,prior.push((after.len() as int,mark))),
        chronology(after,prior.push((after.len() as int,mark))) =~=
            chronology(before,prior).push(project(mark,after.last())),
{
    let n = prior.len() as int;
    let next = prior.push((after.len() as int,mark));
    assert(after.take(before.len() as int) =~= before);
    assert(after.take(after.len() as int) =~= after);
    assert forall|i:int| 0 <= i < next.len() implies {
        let cut = #[trigger] next[i];
        let from = cursor(begin,next,i);
        &&& begin <= from <= cut.0 <= after.len()
        &&& lifted::<P,C>(abi,after.take(from),after.take(cut.0),cut.1)
    } by {
        if i == n {
            assert(cursor(begin,next,i) == before.len());
        } else {
            assert(next[i] == prior[i]);
            assert(cursor(begin,next,i) == cursor(begin,prior,i));
            assert(after.take(cursor(begin,next,i)) =~= before.take(cursor(begin,prior,i)));
            assert(after.take(next[i].0) =~= before.take(prior[i].0));
        }
    }
    assert forall|i:int| 0 <= i < prior.len() implies #[trigger] chronology(after,next)[i] == chronology(before,prior)[i] by {
        assert(next[i] == prior[i]);
        assert(prior[i].0 <= before.len());
        if next[i].0 > 0 {
            assert(after[next[i].0-1] == before[prior[i].0-1]);
        }
    }
}

#[verifier::reject_recursive_types(I)]
#[verifier::reject_recursive_types(P)]
#[verifier::reject_recursive_types(C)]
pub(super) struct Native<I:NativeIo,P:NativePath,C:Editor<Io=I>> {
    io: Inspect<I>,
    start: Ghost<int>,
    cuts: Ghost<Seq<Cut<P,C>>>,
}

impl<I:NativeIo,P:NativePath,C:Editor<Io=I>> Native<I,P,C> {
    spec fn recorded(self) -> bool { journal::<P,C>(self.io.abi,self.io.kernel.history(),self.start@,self.cuts@) }

    pub(super) closed spec fn native_receipts(&self) -> bool {
        self.recorded() && self.events() == chronology(self.io.kernel.history(),self.cuts@)
    }

    pub(super) proof fn prove_native_receipts(&self)
        requires self.events().len() > 0,
        ensures self.native_receipts(),
    {}

    spec fn prefix(&self, i:int) -> History {
        self.io.kernel.history().take(cursor(self.start@,self.cuts@,i))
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

    proof fn lifted_at(&self, i:int)
        requires self.native_receipts(), 0 <= i < self.cuts@.len(),
        ensures lifted::<P,C>(self.io.abi,self.prefix(i),self.prefix(i+1),self.cuts@[i].1),
            self.events()[i] == project(self.cuts@[i].1,self.last(i)),
    {
        let cut = self.cuts@[i];
        if cut.0 > 0 {
            assert(self.last(i) == self.io.kernel.history()[cut.0-1]);
        } else {
            assert(self.prefix(i+1) == Seq::empty());
            match cut.1 {
                Lift::Edit(_,_,_,_,_) | Lift::PathRejected(_) => {},
                _ => { assert(false); }
            }
        }
    }

    pub(super) proof fn prove_native_commit(&self, staged:P, dest:P, mode:RenameMode)
        requires self.native_receipts(), publication::commit_operands(self.events(),staged,dest,mode),
        ensures self.native_commit(staged,dest,mode),
    {
        let log = self.events();
        if log.len() >= 7 {
            let (path,name) = P::parts(dest.bytes())->Some_0;
            let file = log[5]->Parent_1->Ok_0;
            self.lifted_at(5);
            assert(self.cuts@[5].1 is Parent);
            assert(self.last(5) == (directory(self.io.abi,path),Reply::Opened(file.descriptor)));
            self.lifted_at(6);
            if name.contains(0u8) {
                assert(self.cuts@[6].1 is PathRejected);
            } else {
                assert(self.cuts@[6].1 is Destination);
            }
            if log.len() >= 8 {
                self.lifted_at(7);
                if staged.bytes().contains(0u8) || name.contains(0u8) {
                    assert(self.cuts@[7].1 is PathRejected);
                } else {
                    assert(self.cuts@[7].1 is Rename);
                }
            }
            if log.len() == 9 {
                self.lifted_at(8);
                assert(self.cuts@[8].1 is Sync);
            }
        }
    }

    pub(super) fn new(io:I, abi:Abi) -> (r:Self)
        ensures r.events().len() == 0,
    {
        let ghost begin = io.history().len() as int;
        Self { io: Inspect { kernel: io, abi, begin: Ghost(begin) }, start: Ghost(begin), cuts: Ghost(Seq::empty()) }
    }
}
}

verus! {
impl<I:NativeIo,P:NativePath,C:Editor<Io=I>> Publication<P,File,C,Error> for Native<I,P,C> {
    closed spec fn events(&self) -> Seq<Report<P,C>> {
        if self.recorded() { chronology(self.io.kernel.history(),self.cuts@) } else { Seq::empty() }
    }

    fn open(&mut self, path:&P) -> (r:Result<File,Error>) {
        let bytes = path.as_bytes();
        let valid = safe_string(bytes);
        observe_call!(self, answer = if valid {
            os(staged_open(&mut self.io.kernel,self.io.abi,bytes))
        } else { Err(Error::Os(22)) },
            if valid { Lift::Open(*path) } else { Lift::PathRejected(Event::Open(*path,answer)) })
    }

    fn stat(&mut self, file:&File) -> (r:Result<Entry,Error>) {
        observe_call!(self, answer = os(staged_stat(&mut self.io.kernel,self.io.abi,file)), Lift::Stat)
    }

    fn edit(&mut self, file:&File, size:u64, edit:C) -> (r:EditResult) {
        let mut called = Ghost(None);
        observe_call!(self, answer = {
            let abi = self.io.abi;
            let io = &mut self.io;
            pinned!("publication-edit.rs")
        }, Lift::Edit(*file,size,edit,called.view(),answer))
    }

    fn sync(&mut self, file:&File) -> (r:Result<(),Error>) {
        observe_call!(self, answer = os(sync(&mut self.io.kernel,self.io.abi,file)), Lift::Sync)
    }

    #[verifier::rlimit(20)]
    fn lookup(&mut self, path:&P) -> (r:Lookup<Entry,Error>) {
        let bytes = path.as_bytes();
        let valid = safe_string(bytes);
        observe_call!(self, answer = if valid {
            lookup_os(staged_lookup(&mut self.io.kernel,self.io.abi,bytes))
        } else { Lookup::Failed(Error::Os(22)) },
            if valid { Lift::Lookup(*path) } else { Lift::PathRejected(Event::Lookup(*path,answer)) })
    }

    fn parent(&mut self, path:&[u8]) -> (r:Result<File,Error>) {
        let valid = safe_string(path);
        let ghost asked = path@;
        observe_call!(self, answer = if valid {
            os(parent(&mut self.io.kernel,self.io.abi,path))
        } else { Err(Error::Os(22)) },
            if valid { Lift::Parent } else { Lift::PathRejected(Event::Parent(asked,answer)) })
    }

    fn destination(&mut self, parent:&File, name:&[u8]) -> (r:Lookup<bool,Error>) {
        let valid = safe_string(name);
        let ghost asked = name@;
        observe_call!(self, answer = if valid {
            lookup_os(destination(&mut self.io.kernel,self.io.abi,parent,name))
        } else { Lookup::Failed(Error::Os(22)) },
            if valid { Lift::Destination } else { Lift::PathRejected(Event::Destination(*parent,asked,answer)) })
    }

    fn rename(&mut self, from:&P, parent:&File, name:&[u8], exclusive:bool) -> (r:Result<(),Error>) {
        let path = from.as_bytes();
        let valid = safe_string(path) && safe_string(name);
        let ghost asked = name@;
        observe_call!(self, answer = if valid {
            os(rename(&mut self.io.kernel,self.io.abi,path,parent,name,exclusive))
        } else { Err(Error::Os(22)) },
            if valid { Lift::Rename(*from) } else {
                Lift::PathRejected(Event::Rename(*from,*parent,asked,exclusive,answer))
            })
    }
}
}
