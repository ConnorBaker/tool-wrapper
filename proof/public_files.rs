//! Dispatch the public file helpers through the shared native file laws.

use crate::artifact_exact_write::{
    Error,
    pwrite::{self, Scoped},
};
use crate::inputs::RewriteError;
use crate::read_budget::{ReadSource, RegularFiles};
use crate::response_diagnostic::{Category, IoDiagnostic, Literal};
use crate::response_input::{
    self,
    response_open::{Namespace, Os, RegularInput, read_regular},
};
use crate::response_stage::{Kernel, LinuxDescriptors, descriptor_table};
use crate::{
    file_identity::{Entry, FileIdentity, same_identity},
    native_commit::{self, Abi, Call, Observations, Reply},
    native_direct_output::{PathIo, entry_follow, followed_entry},
    native_metadata::{Stat, file_identity},
    path_coordinates::{WorkingDirectory, cwd_effect},
    remap::{self, mapped, mapped_directory},
};
use crate::{
    inputs, read_budget,
    staged::{self, Duplicate, OpenFile, Owners, Storage},
};

use std::sync::Arc;
use vstd::prelude::*;

#[path = "public_files_cwd.rs"]
mod cwd_native;
use crate::native_fcntl::Target as Libc;
pub(crate) use cwd_native::CwdKernel;
use cwd_native::{Observation, getcwd, resolved};

verus! {

type Stage<K> = LinuxDescriptors<K>;
type Files<K> = Owners<Arc<Scoped<<K as Kernel>::File>>>;
type Reserved<K> = Result<(Vec<u8>, Scoped<<K as Kernel>::File>), Error>;

fn open_regular<N:Namespace>(io:&mut RegularInput<N>, path:&[u8]) -> (r:read_budget::OpenResult<RegularInput<N>>)
    requires old(io).events().len() == 0,
    ensures final(io).origin()==old(io).origin(), final(io).recorded(),
        read_budget::opened::<RegularInput<N>>(final(io).events(),path@,match r {
        Ok((file,info)) => Ok((file.handle(),info)), Err(e) => Err(e),
    }), match r {
        Ok((file,info)) => file.state() is Open && file.on_owner(file.handle())
            && final(io).handed_over(path@,file.handle(),info),
        Err(e) => final(io).restored() && final(io).stream_bound() && final(io).failure(path@,e),
    },
{
    let result=include!(concat!(env!("RUST_RESPONSE_OPEN"), "/public_open.rs"));
    proof {
        if let Ok((file,_))=&result { file.bind(); }
        io.finish_open(path@,match &result { Ok((h,m))=>Ok((h.handle(),*m)), Err(e)=>Err(*e) });
    }
    result
}

fn anonymous_file<K:Kernel>(storage:&mut Stage<K>, name:&[u8]) -> (r:Result<Scoped<K::File>,Error>)
    ensures staged::created(old(storage),final(storage),name,r),
{
    include!(concat!(env!("RUST_RESPONSE_STAGE"), "/public_anonymous.rs"))
}

fn reserve<K:Kernel>(files:&mut Files<K>, storage:&mut Stage<K>, name:&[u8]) -> (r:Reserved<K>)
    ensures old(storage).releases().is_prefix_of(final(storage).releases()),
        inputs::reserved(old(storage),final(storage),name,old(files).0@,final(files).0@,r),
{
    include!(concat!(env!("RUST_RESPONSE_STAGE"), "/public_reserve.rs"))
}

type Edit<E> = Result<Option<Vec<u8>>,E>;
type Rewritten<K> = Edit<RewriteError<Os<K>>>;

spec fn returned<K:Kernel>(before:&K,after:&K,live:Files<K>,input:Option<Seq<u8>>)->bool {
    let start=descriptor_table(before);
    let end=descriptor_table(after);
    &&& native_commit::retains(before,after)
    &&& after.history()==before.history().push((Call::RewriteReturned(input),Reply::Done))
    &&& forall|i:int| 0<=i<live.0@.len() ==> {
        let slot=(#[trigger] live.0@[i]).slot();
        start.contains_key(slot) ==> end.contains_key(slot) && end[slot].description==start[slot].description
    }
}

// Destruction and a returning callback can both run user code. Protect
// the live owners, but take a new observation of the rest of the table.
trait Rewrite: InputKernel+Kernel {
    fn discard<C>(&mut self,files:&Files<Self>,unused:C)
        ensures returned(old(self),final(self),*files,None);

    fn after_call(&mut self,files:&Files<Self>,bytes:&[u8])
        ensures returned(old(self),final(self),*files,Some(bytes@));
}

fn invoke<K:Rewrite,C:FnOnce(&[u8])->Edit<Os<K>>>(
    storage:&mut Stage<K>,files:&Files<K>,rewrite:C,bytes:&[u8],ready:&mut Ghost<Stage<K>>,
) -> (r:Edit<Os<K>>)
    requires rewrite.requires((bytes,)),
    ensures final(ready)@==*final(storage), rewrite.ensures((bytes,),r), returned(&old(storage).0,&final(storage).0,*files,Some(bytes@)),
{
    let decision=rewrite(bytes);
    storage.0.after_call(files,bytes);
    *ready=Ghost(*storage);
    decision
}

#[verifier::prophetic]
spec fn rewritten<K:Rewrite,C:FnOnce(&[u8])->Edit<Os<K>>>(
    files:Files<K>,out:Files<K>,reader:RegularInput<K>,ready:Stage<K>,end:Stage<K>,
    name:&[u8],path:&[u8],editor:C,r:Rewritten<K>,
) -> bool {
    &&& reader.recorded() && reader.restored() && reader.stream_bound()
    &&& exists|remaining:usize,read:Result<Seq<u8>,read_budget::ReadError<Os<K>>>|
        #[trigger] read_budget::read_result::<RegularInput<K>>(reader.events(),path@,usize::MAX,remaining,read)
        && match read {
            Err(e) => returned(&reader.actor(),&end.0,files,None) && reader.failure(path@,e)
                && out==files && r==Err(RewriteError::Read(e)),
            Ok(bytes) => returned(&reader.actor(),&ready.0,files,Some(bytes))
                && exists|input:&[u8],decision:Edit<Os<K>>|
                    input@==bytes && #[trigger] editor.ensures((input,),decision) && match decision {
                        Err(e) => r==Err(RewriteError::Edit(e)) && out==files && end==ready,
                        Ok(None) => r==Ok(None) && out==files && end==ready,
                        Ok(Some(image)) => match r {
                            Ok(Some(p)) => staged::stored(files.0@,out.0@,image@,Result::<_,Os<K>>::Ok(p))
                                && staged::store_success(&ready,&end,name,image@,*out.0@.last()),
                            Err(RewriteError::Store(e)) => out.0@==files.0@ && store_error(&ready,&end,name,image@,e),
                            _ => false,
                        },
                    },
        }
    &&& r matches Err(RewriteError::Read(e)) ==> reader.failure(path@,e)
}

// A caller can recover the callback cut from the retained history. In
// particular, a slot the callback occupied is unavailable to the store.
proof fn rewrite_scope<K:Rewrite,C:FnOnce(&[u8])->Edit<Os<K>>>(
    files:Files<K>,out:Files<K>,reader:RegularInput<K>,ready:Stage<K>,end:Stage<K>,
    name:&[u8],path:&[u8],editor:C,r:Rewritten<K>,
)
    requires rewritten(files,out,reader,ready,end,name,path,editor,r),
    ensures ({
        let start=reader.origin().1;
        let i=reader.actor().history().len() as int;
        let later=crate::native_directory::descriptors(end.0.slots_at(i+1));
        &&& native_commit::retains(&start,&end.0) && native_commit::retains(&reader.actor(),&end.0)
        &&& i<end.0.history().len() && end.0.slots_at(i)==native_commit::current_slots(&start)
        &&& end.0.history()[i].0 matches Call::RewriteReturned(bytes)
            && (bytes is None) == (r matches Err(RewriteError::Read(_)))
        &&& match r {
            Ok(Some(path)) => {
                let fd=out.0@.last().slot();
                &&& out.0@.len()==files.0@.len()+1 && staged::names_slot(path@,fd)
                &&& !later.contains_key(fd) && end.table().contains_key(fd)
                &&& later.submap_of(end.table())
            },
            _ => out.0@==files.0@ && end.table()==later,
        }
        &&& !(r matches Ok(Some(_))) && !(r matches Err(RewriteError::Store(_))) ==> end.0.history().len()==i+1
    }),
{
    let done=reader.actor();
    let cut=if r matches Err(RewriteError::Read(_)) { end.0 } else { ready.0 };
    assert(native_commit::retains(&done,&cut));
    assert(native_commit::retains(&cut,&end.0));
    native_commit::retain(&done,&cut,&end.0);
    native_commit::retain(&reader.origin().1,&done,&end.0);
    let i=done.history().len() as int;
    assert(cut.history().len()==i+1);
    assert(end.0.history()[i]==cut.history()[i]);
    assert(end.0.slots_at(i+1)==native_commit::current_slots(&cut));
    if let Ok(Some(path))=r {
        let fd=out.0@.last().slot();
        assert forall|s:u32| ready.table().contains_key(s)
            implies end.table().contains_key(s) && (#[trigger] end.table()[s])==ready.table()[s] by {
            assert(s!=fd);
        }
    }
}

fn stage_rewrite<K:Rewrite,C:FnOnce(&[u8])->Edit<Os<K>>>(
    files:&mut Files<K>, reader:&mut RegularInput<K>, storage:&mut Stage<K>,
    name:&[u8], path:&[u8], rewrite:C,
) -> (r:(Rewritten<K>,Ghost<RegularInput<K>>,Ghost<Stage<K>>))
    requires forall|input:&[u8]| #[trigger] rewrite.requires((input,)),
    ensures r.1@.origin()==(crate::native_task::HOST,old(storage).0),
        rewritten(*old(files),*final(files),r.1@,r.2@,*final(storage),name,path,rewrite,r.0),
{
    reader.swap_actor(&mut storage.0);
    let mut seen=Ghost(*reader);
    let mut ready=Ghost(*storage);
    let result = include!(concat!(env!("RUST_RESPONSE_STAGE"), "/public_rewrite.rs"));
    assert(rewritten(*old(files),*files,seen@,ready@,*storage,name,path,rewrite,result));
    (result,seen,ready)
}

pub(crate) trait InputKernel: Namespace<Handle=Self::Reader> + Sized {
    type Reader: crate::response_input::Kernel<Error=Self::Source>;
    type Source: Literal;

    // Only the pinned core::io::Error::WRITE_ALL_EOF constant is needed.
    fn write_all_eof() -> (e:Os<Self>)
        ensures (e.category(),e.message())==include!(concat!(env!("RUST_RESPONSE_STAGE"),"/write-zero.rs")),
            e.payload() is None, <Self::Reader as crate::response_input::Kernel>::raw_errno(e) is None;
}

// The positioned writer keeps just the standard error discriminant. Its
// native store has no editor, so both possible cases have a standard source.
pub(crate) open spec fn store_error<K:InputKernel+Kernel>(before:&LinuxDescriptors<K>,after:&LinuxDescriptors<K>,
    name:&[u8],bytes:Seq<u8>,source:Os<K>) -> bool {
    let code=<K::Reader as crate::response_input::Kernel>::raw_errno(source);
    exists|e:Error| #[trigger] staged::store_error(before,after,name,bytes,e) && match e {
        Error::Os(n) => source==K::os_error(n) && code==Some(n),
        Error::WriteZero => code is None && source.payload() is None
            && source.category() is WriteZero && source.message()==b"failed to write whole buffer"@,
        Error::Other(_) => false,
    }
}

pub(crate) fn stage<K:InputKernel+Kernel>(files:&mut Files<K>,storage:&mut LinuxDescriptors<K>,
    name:&[u8],bytes:&[u8]) -> (r:Result<Vec<u8>,Os<K>>)
    ensures staged::stored(old(files).0@,final(files).0@,bytes@,r),
        r matches Err(e) ==> store_error(old(storage),final(storage),name,bytes@,e),
        r is Ok ==> staged::store_success(old(storage),final(storage),name,bytes@,*final(files).0@.last()),
{
    match stage_raw(files,storage,name,bytes) {
        Ok(path) => Ok(path),
        Err(raw) => {
            proof { crate::response_stage::storage_failure(old(storage),storage,name,bytes@,raw); }
            Err(if let Error::Os(n)=raw { K::from_raw_os_error(n) } else { K::write_all_eof() })
        }
    }
}

fn stage_raw<K:Kernel>(files:&mut Files<K>, storage:&mut Stage<K>, name:&[u8], contents:&[u8]) -> (r:Result<Vec<u8>,Error>)
    ensures staged::stored(old(files).0@,final(files).0@,contents@,r),
        old(storage).releases().is_prefix_of(final(storage).releases()),
        r matches Err(e) ==> staged::store_error(old(storage),final(storage),name,contents@,e),
        r is Ok ==> staged::store_success(old(storage),final(storage),name,contents@,*final(files).0@.last()),
{
    include!(concat!(env!("RUST_RESPONSE_STAGE"), "/public_stage.rs"))
}

pub(super) open spec fn ascii(bytes:Seq<u8>) -> bool {
    forall|i:int| 0 <= i < bytes.len() ==> #[trigger] bytes[i] < 128
}

fn ascii_slot_path(slot:u32) -> (path:Vec<u8>)
    ensures staged::names_slot(path@,slot), ascii(path@),
{
    let path = staged::slot_path(slot);
    proof {
        let prefix = staged::PROC_SELF_FD@;
        assert(ascii(prefix));
        assert forall|i:int| 0 <= i < path@.len() implies #[trigger] path@[i] < 128 by {
            if i < prefix.len() { assert(path@[i] == prefix[i]); }
            else { assert(path@[i] == path@.skip(prefix.len() as int)[i-prefix.len()]); }
        }
    }
    path
}

// The pinned UTF-8 validator accepts every all-ASCII byte sequence.
// String's checked branch keeps the Vec, so its byte view is the same.
pub(super) trait Utf8 {
    fn validate(bytes:&[u8]) -> (r:Result<(),()>) ensures ascii(bytes@) ==> r is Ok;
}

fn ascii_string<U:Utf8>(vec:Vec<u8>) -> (r:Result<Vec<u8>,()>)
    ensures ascii(vec@) ==> r == Ok(vec),
{
    include!(concat!(env!("RUST_RESPONSE_STAGE"), "/ascii_string.rs"))
}

fn wrapping_abs(raw:i32) -> (r:i32)
    requires raw >= 0,
    ensures r == raw,
{
    include!(concat!(env!("RUST_RESPONSE_STAGE"), "/wrapping_abs.rs"))
}

fn unsigned_abs(raw:i32) -> (r:u32)
    requires raw >= 0,
    ensures r == raw,
{
    include!(concat!(env!("RUST_RESPONSE_STAGE"), "/unsigned_abs.rs"))
}

pub(super) fn descriptor_path<U:Utf8>(raw:i32) -> (path:Vec<u8>)
    requires raw >= 0,
    ensures staged::names_slot(path@,raw as u32),
{
    let result = include!(concat!(env!("RUST_RESPONSE_STAGE"), "/public_descriptor.rs"));
    let Ok(path) = result else { unreachable!() };
    path
}

fn descriptor_file<U:Utf8,K:pwrite::Kernel>(file:&K) -> (path:Vec<u8>)
    ensures staged::names_slot(path@,file.slot()),
{
    descriptor_path::<U>(file.descriptor())
}

type Bytes = Seq<u8>;
type Rules = Seq<(Bytes,Bytes)>;
type Sample<E> = (Bytes,Result<Entry,E>);
type Receipt = (Sample<i32>, Seq<(Call,Reply)>);

pub(crate) trait Follow {
    type Error;
    spec fn samples(&self) -> Seq<Sample<Self::Error>>;
    spec fn connected(&self) -> bool;

    fn stat(&mut self, path: &[u8]) -> (reply: Result<Entry,Self::Error>)
        requires old(self).connected(),
        ensures final(self).connected(), final(self).samples() == old(self).samples().push((path@,reply));
}

spec fn bytes(path: Option<Vec<u8>>) -> Option<Bytes> {
    match path { Some(path) => Some(path@), None => None }
}

impl<S: Follow> remap::Directories for S {
    type Status = Result<Entry,S::Error>;

    closed spec fn samples(&self) -> Seq<Sample<S::Error>> { Follow::samples(self) }
    closed spec fn connected(&self) -> bool { Follow::connected(self) }

    closed spec fn identity_of(status: Self::Status) -> Option<FileIdentity> {
        match status { Ok(s) => Some(s.version.sampled_identity()), Err(_) => None }
    }

    fn identity(&mut self, path: &[u8]) -> (id: Option<FileIdentity>) {
        include!(concat!(env!("PUBLIC_FILES"), "/identity.rs"))
    }
}

spec fn calls(receipts:Seq<Receipt>) -> Seq<(Call,Reply)>
    decreases receipts.len(),
{
    if receipts.len() == 0 { Seq::empty() }
    else { calls(receipts.drop_last()) + receipts.last().1 }
}

struct NativeFollow<I:PathIo> {
    io:I,
    abi:Abi,
    base:Ghost<Seq<(Call,Reply)>>,
    receipts:Ghost<Seq<Receipt>>,
}

impl<I:PathIo> NativeFollow<I> {
    spec fn observes(&self) -> bool {
        self.io.history() == self.base@ + calls(self.receipts@)
            && forall|i:int| 0 <= i < self.receipts@.len() ==>
                #[trigger] followed_entry(self.abi,self.receipts@[i].0.0,self.receipts@[i].1,self.receipts@[i].0.1)
    }

    fn new(io:I,abi:Abi) -> (view:Self)
        ensures Follow::samples(&view).len() == 0, view.observes(), view.io == io, view.abi == abi,
    {
        let ghost base = io.history();
        NativeFollow { io, abi, base:Ghost(base), receipts:Ghost(Seq::empty()) }
    }
}

impl<I:PathIo> Follow for NativeFollow<I> {
    type Error = i32;

    closed spec fn samples(&self) -> Seq<Sample<i32>> {
        self.receipts@.map_values(|receipt:Receipt| receipt.0)
    }

    closed spec fn connected(&self) -> bool { self.observes() }

    fn stat(&mut self,path:&[u8]) -> (reply:Result<Entry,i32>) {
        let ghost before = self.io.history();
        let ghost receipts = self.receipts@;
        let reply = entry_follow(&mut self.io,self.abi,path);
        proof {
            let suffix = self.io.history().skip(before.len() as int);
            let record:Receipt = ((path@,reply),suffix);
            self.receipts = Ghost(receipts.push(record));
            assert(self.receipts@.drop_last() =~= receipts);
            assert(self.io.history() =~= before+suffix);
            assert(self.io.history() =~= self.base@+calls(self.receipts@));
            assert(Follow::samples(self) =~= receipts.map_values(|receipt:Receipt| receipt.0).push(record.0));
            assert forall|i:int| 0 <= i < self.receipts@.len() implies
                #[trigger] followed_entry(self.abi,self.receipts@[i].0.0,self.receipts@[i].1,self.receipts@[i].0.1) by {
                    if i < receipts.len() { assert(self.receipts@[i] == receipts[i]); }
                };
        }
        reply
    }
}

struct PathPrefixMap(Vec<(Vec<u8>,Vec<u8>)>);

const ERANGE: i32 = 34;
type CwdSample = (usize, Result<Seq<u8>,i32>, Seq<Observation>);

spec fn cwd_capture(libc: Libc, before: Seq<CwdSample>, after: Seq<CwdSample>, report: Result<Seq<u8>,i32>) -> bool {
    &&& before.is_prefix_of(after)
    &&& after.len() > before.len()
    &&& after.last().1 == report && report != Err(ERANGE)
    &&& cwd_reports(after) == cwd_reports(before).push(report)
    &&& forall|i:int| before.len() <= i < after.len() ==>
        512 <= (#[trigger] after[i]).0 <= isize::MAX &&
            resolved(libc, after[i].0, after[i].2, after[i].1)
    &&& forall|i:int| before.len() <= i < after.len() - 1 ==>
        #[trigger] after[i].1 == Err(ERANGE) && after[i].0 < after[i+1].0
}

spec fn cwd_reports(calls:Seq<CwdSample>) -> Seq<Result<Seq<u8>,i32>>
    decreases calls.len(),
{
    if calls.len() == 0 { Seq::empty() }
    else if calls.last().1 == Err(ERANGE) { cwd_reports(calls.drop_last()) }
    else { cwd_reports(calls.drop_last()).push(calls.last().1) }
}

spec fn cwd_reply(r: Result<Vec<u8>,i32>) -> Result<Seq<u8>,i32> {
    match r { Ok(path) => Ok(path@), Err(error) => Err(error) }
}

pub(crate) struct Cwd<K> { kernel: K, calls: Ghost<Seq<CwdSample>> }

impl<K:CwdKernel> Cwd<K> {
    pub(crate) closed spec fn live(&self) -> Set<i32> { self.kernel.live() }

    pub(crate) proof fn preserved(before:Self,after:Self)
        requires cwd_effect(before,after),
        ensures before.live()==after.live(),
    {}

    pub(crate) closed spec fn unused(&self) -> bool { self.calls@.len() == 0 }

    pub(crate) closed spec fn first_capture(&self) -> bool {
        self.unused() || cwd_capture(K::libc(), Seq::empty(), self.calls@, self.calls@.last().1)
    }

    pub(crate) proof fn first_effect(before:Self, after:Self)
        requires before.unused(), cwd_effect(before,after),
        ensures after.first_capture(),
    {
        if after.observations().len() > 0 {
            assert(before.calls@ =~= Seq::empty());
        }
    }

    fn current_dir(&mut self) -> (result: Result<Vec<u8>,i32>)
        ensures final(self).kernel.live()==old(self).kernel.live(),
            cwd_capture(K::libc(),old(self).calls@,final(self).calls@,cwd_reply(result)),
            result matches Ok(path) ==> crate::path_coordinates::clean_root(path@),
    {
        let mut capacity = include!(concat!(env!("PUBLIC_FILES"), "/cwd-initial.rs"));
        let ghost prior = old(self).calls@;
        let ghost start = prior.len() as int;
        let ghost libc = K::libc();
        loop
            invariant 512 <= capacity <= isize::MAX as usize, prior == old(self).calls@, start == prior.len(),
                prior.is_prefix_of(self.calls@), self.kernel.live()==old(self).kernel.live(),
                cwd_reports(self.calls@) == cwd_reports(prior),
                libc == K::libc(),
                forall|i:int| start <= i < self.calls@.len() ==>
                    512 <= (#[trigger] self.calls@[i]).0 <= isize::MAX &&
                        resolved(libc, self.calls@[i].0, self.calls@[i].2, self.calls@[i].1),
                self.calls@.len() > start ==> self.calls@.last().0 < capacity,
                forall|i:int| start <= i < self.calls@.len() ==>
                    #[trigger] self.calls@[i].1 == Err(ERANGE) &&
                    (i + 1 < self.calls@.len() ==> self.calls@[i].0 < self.calls@[i+1].0),
            decreases isize::MAX as int - capacity,
        {
            let ghost calls = self.calls@;
            let (reply, native) = getcwd(&mut self.kernel, capacity);
            self.calls = Ghost(calls.push((capacity,cwd_reply(reply),native@)));
            proof {
                let log = self.calls@;
                assert(log.drop_last() =~= calls);
                assert(calls.is_prefix_of(log));
                assert(prior.is_prefix_of(log));
                assert(cwd_reports(log) == if cwd_reply(reply) == Err(ERANGE) {
                    cwd_reports(calls)
                } else { cwd_reports(calls).push(cwd_reply(reply)) });
                assert forall|i:int| start <= i < log.len() - 1 implies
                    #[trigger] log[i].1 == Err(ERANGE) && log[i].0 < log[i+1].0 by {
                    if i == calls.len() - 1 {
                        assert(log[i] == calls.last());
                        assert(log[i+1].0 == capacity);
                    }
                }
            }
            match reply {
                Ok(path) => return Ok(path),
                Err(error) => if include!(concat!(env!("PUBLIC_FILES"), "/cwd-terminal.rs")) { return Err(error); },
            }
            capacity = include!(concat!(env!("PUBLIC_FILES"), "/cwd-grow.rs"));
        }
    }
}

impl<K:CwdKernel> WorkingDirectory for Cwd<K> {
    type Error = i32;

    closed spec fn observations(&self) -> Seq<Result<Seq<u8>,i32>> {
        cwd_reports(self.calls@)
    }

    closed spec fn sampled(before:Self, after:Self) -> bool {
        before.kernel.live()==after.kernel.live() &&
            cwd_capture(K::libc(),before.calls@,after.calls@,after.calls@.last().1)
    }

    fn current_dir(&mut self) -> Result<Vec<u8>,i32> { Cwd::current_dir(self) }
}


fn working_directory<S: Follow>(paths: &PathPrefixMap, cwd: &[u8], status: &mut S)
    -> (result: Option<Vec<u8>>)
    requires old(status).connected(),
    ensures final(status).connected(),
        old(status).samples().is_prefix_of(final(status).samples()),
        mapped_directory(mapped(paths.0.deep_view(),cwd@),
            remap::identities::<S>(final(status).samples().skip(old(status).samples().len() as int)),bytes(result)),
{
    include!(concat!(env!("PUBLIC_FILES"), "/directory.rs"))
}

fn mapped_working_directory<C: WorkingDirectory,S: Follow>(
    paths: &PathPrefixMap, cwd_source: &mut C, status: &mut S,
) -> (result: Option<Vec<u8>>)
    requires old(status).connected(),
    ensures final(status).connected(),
        final(cwd_source).observations().len() == old(cwd_source).observations().len() + 1,
        final(cwd_source).observations().drop_last() == old(cwd_source).observations(),
        old(status).samples().is_prefix_of(final(status).samples()),
        match final(cwd_source).observations().last() {
            Err(_) => final(status).samples() == old(status).samples() && result is None,
            Ok(cwd) => crate::path_coordinates::clean_root(cwd) &&
                mapped_directory(mapped(paths.0.deep_view(),cwd),
                    remap::identities::<S>(final(status).samples().skip(old(status).samples().len() as int)),bytes(result)),
        },
{
    include!(concat!(env!("PUBLIC_FILES"), "/mapped.rs"))
}

fn mapped_native<K:CwdKernel,S:Follow>(
    paths: &PathPrefixMap, cwd_source: &mut Cwd<K>, status: &mut S,
) -> (result: Option<Vec<u8>>)
    requires old(status).connected(),
    ensures final(status).connected(),
        cwd_capture(K::libc(),old(cwd_source).calls@,final(cwd_source).calls@,
            final(cwd_source).calls@.last().1),
        old(status).samples().is_prefix_of(final(status).samples()),
        match final(cwd_source).calls@.last().1 {
            Err(_) => final(status).samples() == old(status).samples() && result is None,
            Ok(path) => crate::path_coordinates::clean_root(path) &&
                mapped_directory(mapped(paths.0.deep_view(),path),
                    remap::identities::<S>(final(status).samples().skip(old(status).samples().len() as int)),bytes(result)),
        },
{
    include!(concat!(env!("PUBLIC_FILES"), "/mapped.rs"))
}

fn same_file(a: &Stat, b: &Stat) -> (same: bool)
    ensures same == (a.dev == b.dev && a.ino == b.ino),
{
    include!(concat!(env!("PUBLIC_FILES"), "/same.rs"))
}

fn special_file<I:PathIo>(path: &[u8], status: &mut NativeFollow<I>) -> (special: bool)
    requires Follow::connected(old(status)),
    ensures Follow::connected(final(status)), final(status).samples().drop_last() == old(status).samples(),
        final(status).samples().len() == old(status).samples().len() + 1,
        final(status).samples().last().0 == path@,
        special == match final(status).samples().last().1 { Ok(info) => !info.regular, Err(_) => false },
{
    include!(concat!(env!("PUBLIC_FILES"), "/special.rs"))
}

}
