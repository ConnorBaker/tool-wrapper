//! Dispatch the public file helpers through the shared native file laws.

use crate::artifact_exact_write::pwrite::{self, Scoped};
use crate::inputs::RewriteError;
use crate::read_budget::{ReadSource, RegularFiles};
use crate::response_input::{
    self,
    response_open::{Namespace, Os, RegularInput, read_regular},
};
use crate::response_stage::{self, Kernel, LinuxDescriptors, appended, descriptor_table};
use crate::{
    file_identity::{Entry, FileIdentity, same_identity},
    native_commit::{self, Abi, Call, Observations, Reply, current_slots, restored_slots},
    native_direct_output::{PathIo, entry_follow, followed_entry},
    native_metadata::{Stat, file_identity},
    path_coordinates::{WorkingDirectory, cwd_effect},
    public_values::{
        self, PathPrefixMap, Rules,
        environment::{Environment, lookup},
    },
    remap::{self, Directories, mapped, mapped_directory},
};
use crate::{
    inputs, read_budget,
    staged::{self, Duplicate, OpenFile, Owners, Storage, StoreError},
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
type Reserved<K> = inputs::ReservedInput<Scoped<<K as Kernel>::File>, Os<K>>;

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

fn anonymous_file<K:Kernel>(storage:&mut Stage<K>, name:&[u8]) -> (r:Result<Scoped<K::File>,Os<K>>)
    ensures staged::created(old(storage),final(storage),name,r),
{
    include!(concat!(env!("RUST_RESPONSE_STAGE"), "/public_anonymous.rs"))
}

fn reserve<K:Kernel>(files:&mut Files<K>, storage:&mut Stage<K>, name:&[u8]) -> (r:Reserved<K>)
    ensures old(storage).releases().is_prefix_of(final(storage).releases()),
        inputs::reserved(old(storage),final(storage),name,old(files).0@,final(files).0@,r),
        match r {
            Err(_) => restored_slots(&old(storage).0,&final(storage).0),
            Ok((_,writer)) => appended(&old(storage).0,&final(storage).0,final(files).0@.last().slot(),Some(writer.slot())),
        },
{
    let result=include!(concat!(env!("RUST_RESPONSE_STAGE"), "/public_reserve.rs"));
    proof {
        match &result {
            Err(e) => response_stage::failed(old(storage),storage,name,None,*e),
            Ok((_,writer)) => {
                let made=choose|made:Stage<K>| #[trigger] staged::created(old(storage),&made,name,Ok(*writer))
                    && staged::copied(&made,storage,writer,Ok(*files.0@.last()));
                native_commit::retain(&old(storage).0,&made.0,&storage.0);
            },
        }
    }
    result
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
trait Rewrite: Kernel {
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
                            Ok(Some(p)) => staged::stored(files.0@,out.0@,image@,Result::<_,StoreError<Os<K>>>::Ok(p))
                                && staged::store_success(&ready,&end,name,image@,*out.0@.last())
                                && appended(&ready.0,&end.0,out.0@.last().slot(),None),
                            Err(RewriteError::Store(e)) => out.0@==files.0@ && staged::store_error(&ready,&end,name,Some(image@),e)
                                && restored_slots(&ready.0,&end.0),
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
        let later=end.0.slots_at(i+1);
        &&& native_commit::retains(&start,&end.0) && native_commit::retains(&reader.actor(),&end.0)
        &&& i<end.0.history().len() && end.0.slots_at(i)==current_slots(&start)
        &&& end.0.history()[i].0 matches Call::RewriteReturned(bytes)
            && (bytes is None) == (r matches Err(RewriteError::Read(_)))
        &&& match r {
            Ok(Some(path)) => {
                let fd=out.0@.last().slot();
                &&& out.0@.len()==files.0@.len()+1 && staged::names_slot(path@,fd)
                &&& !later.contains_key(fd) && current_slots(&end.0).contains_key(fd)
                &&& later.submap_of(current_slots(&end.0))
            },
            _ => out.0@==files.0@ && current_slots(&end.0)==later,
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
    assert(end.0.slots_at(i+1)==current_slots(&cut));
    assert(current_slots(&cut).submap_of(current_slots(&end.0)));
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

pub(crate) fn stage<K:Kernel>(files:&mut Files<K>, storage:&mut Stage<K>, name:&[u8], contents:&[u8]) -> (r:Result<Vec<u8>,StoreError<Os<K>>>)
    ensures staged::stored(old(files).0@,final(files).0@,contents@,r),
        old(storage).releases().is_prefix_of(final(storage).releases()),
        r matches Err(e) ==> staged::store_error(old(storage),final(storage),name,Some(contents@),e),
        r is Ok ==> staged::store_success(old(storage),final(storage),name,contents@,*final(files).0@.last()),
        match r {
            Err(_) => restored_slots(&old(storage).0,&final(storage).0),
            Ok(_) => appended(&old(storage).0,&final(storage).0,final(files).0@.last().slot(),None),
        },
{
    let result=include!(concat!(env!("RUST_RESPONSE_STAGE"), "/public_stage.rs"));
    proof {
        if let Err(e)=&result { response_stage::failed(old(storage),storage,name,Some(contents@),*e); }
        else {
            let fd=files.0@.last().slot();
            let end=current_slots(&storage.0);
            assert(end =~= current_slots(&old(storage).0).insert(fd,end[fd]));
        }
    }
    result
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

fn descriptor_file<U:Utf8,K:pwrite::Kernel>(file:&Scoped<K>) -> (path:Vec<u8>)
    ensures staged::names_slot(path@,file.slot()),
{
    descriptor_path::<U>(file.0.descriptor())
}

type Bytes = Seq<u8>;
type Calls = Seq<(Call,Reply)>;
type Receipt = (Bytes,(Result<Entry,i32>,Calls));

spec fn bytes(path: Option<Vec<u8>>) -> Option<Bytes> {
    match path { Some(path) => Some(path@), None => None }
}

spec fn calls(receipts:Seq<Receipt>) -> Calls
    decreases receipts.len(),
{
    if receipts.len() == 0 { Seq::empty() }
    else { calls(receipts.drop_last()) + receipts.last().1.1 }
}

proof fn append(a:Seq<Receipt>,b:Seq<Receipt>)
    ensures calls(a+b) == calls(a)+calls(b),
    decreases b.len(),
{
    if b.len()==0 { assert(a+b =~= a); }
    else {
        assert((a+b).drop_last() =~= a+b.drop_last());
        append(a,b.drop_last());
        assert(calls(a+b) =~= calls(a)+calls(b));
    }
}

struct NativeFollow<I:PathIo> {
    io:I,
    abi:Abi,
    base:Ghost<I>,
    receipts:Ghost<Seq<Receipt>>,
}

impl<I:PathIo> Directories for NativeFollow<I> {
    type Status = (Result<Entry,i32>,Calls);
    type Origin = (Abi,I);
    closed spec fn samples(&self) -> Seq<Receipt> { self.receipts@ }
    closed spec fn origin(&self) -> Self::Origin { (self.abi,self.base@) }

    closed spec fn connected(&self) -> bool {
        &&& self.io.history() == self.base@.history() + calls(self.receipts@)
        &&& native_commit::unchanged_slots(&self.base@,&self.io)
        &&& forall|i:int| 0 <= i < self.receipts@.len() ==>
            #[trigger] followed_entry(self.abi,self.receipts@[i].0,self.receipts@[i].1.1,self.receipts@[i].1.0)
    }

    closed spec fn identity_of(status: Self::Status) -> Option<FileIdentity> {
        match status.0 { Ok(s) => Some(s.version.sampled_identity()), Err(_) => None }
    }

    fn identity(&mut self, path: &[u8]) -> (id: Option<FileIdentity>) {
        include!(concat!(env!("PUBLIC_FILES"), "/identity.rs"))
    }
}

impl<I:PathIo> NativeFollow<I> {
    spec fn start(io:I,abi:Abi) -> Self {
        NativeFollow { io, abi, base:Ghost(io), receipts:Ghost(Seq::empty()) }
    }

    fn new(io:I,abi:Abi) -> (view:Self)
        ensures view.connected(), view==Self::start(io,abi),
    {
        NativeFollow { io, abi, base:Ghost(io), receipts:Ghost(Seq::empty()) }
    }

    fn stat(&mut self,path:&[u8]) -> (reply:Result<Entry,i32>)
        requires old(self).connected(),
        ensures final(self).connected(), final(self).origin()==old(self).origin(),
            final(self).samples() == old(self).samples().push((path@,(reply,final(self).samples().last().1.1))),
    {
        let ghost before = self.io.history();
        let ghost receipts = self.receipts@;
        let reply = entry_follow(&mut self.io,self.abi,path);
        proof {
            let suffix = self.io.history().skip(before.len() as int);
            self.receipts = Ghost(receipts.push((path@,(reply,suffix))));
            assert(self.receipts@.drop_last() =~= receipts);
            assert(self.io.history() =~= before+suffix);
            assert(self.io.history() =~= self.base@.history()+calls(self.receipts@));
            native_commit::frame_slots(&self.base@,&old(self).io,&self.io);
            assert forall|i:int| 0 <= i < self.receipts@.len() implies
                #[trigger] followed_entry(self.abi,self.receipts@[i].0,self.receipts@[i].1.1,self.receipts@[i].1.0) by {
                    if i < receipts.len() { assert(self.receipts@[i] == receipts[i]); }
                };
        }
        reply
    }

    spec fn extends(&self,after:&Self) -> bool {
        &&& after.connected() && self.origin()==after.origin()
        &&& self.samples().is_prefix_of(after.samples())
        &&& after.io.history() == self.io.history()+calls(after.samples().skip(self.samples().len() as int))
        &&& native_commit::unchanged_slots(&self.io,&after.io)
    }

    proof fn extend(&self,after:&Self)
        requires self.connected(), after.connected(), self.origin()==after.origin(),
            self.samples().is_prefix_of(after.samples()),
        ensures self.extends(after),
    {
        let more = after.samples().skip(self.samples().len() as int);
        assert(self.samples()+more =~= after.samples());
        append(self.samples(),more);
        assert(after.io.history() =~= self.io.history()+calls(more));
        assert forall|i:int| 0<=i<=self.io.history().len()
            implies #[trigger] after.io.slots_at(i) == self.io.slots_at(i) by {
                if i<=self.base@.history().len() { assert(after.io.slots_at(i)==self.base@.slots_at(i)); }
            }
    }
}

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

    // A fallback walk must treat every descriptor held by the caller as live.
    pub(crate) open spec fn covers<I:Observations>(&self,io:&I) -> bool {
        forall|fd:i32| fd>=0 && native_commit::current_slots(io).contains_key(fd as u32)
            ==> #[trigger] self.live().contains(fd)
    }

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


fn working_directory<S: Directories>(paths: &PathPrefixMap, cwd: &[u8], status: &mut S)
    -> (result: Option<Vec<u8>>)
    requires old(status).connected(),
    ensures final(status).connected(), final(status).origin()==old(status).origin(),
        old(status).samples().is_prefix_of(final(status).samples()),
        mapped_directory(mapped(paths.0.deep_view(),cwd@),
            remap::identities::<S>(final(status).samples().skip(old(status).samples().len() as int)),bytes(result)),
{
    include!(concat!(env!("PUBLIC_FILES"), "/directory.rs"))
}

// The map decoded by the public API is also the map used for cwd aliases.
spec fn alias<S:Directories,E>(rules:Rules,cwd:Result<Bytes,E>,before:&S,after:&S,answer:Option<Vec<u8>>) -> bool {
    &&& after.connected() && before.origin()==after.origin() && before.samples().is_prefix_of(after.samples())
    &&& match cwd {
        Err(_) => after.samples() == before.samples() && answer is None,
        Ok(path) => crate::path_coordinates::clean_root(path) &&
            mapped_directory(mapped(rules,path),
                remap::identities::<S>(after.samples().skip(before.samples().len() as int)),bytes(answer)),
    }
}

fn mapped_working_directory<C: WorkingDirectory,S: Directories>(
    paths: &PathPrefixMap, cwd_source: &mut C, status: &mut S,
) -> (result: Option<Vec<u8>>)
    requires old(status).connected(),
    ensures C::sampled(*old(cwd_source),*final(cwd_source)),
        final(cwd_source).observations().len() == old(cwd_source).observations().len() + 1,
        final(cwd_source).observations().drop_last() == old(cwd_source).observations(),
        alias(paths.0.deep_view(),final(cwd_source).observations().last(),old(status),final(status),result),
{
    include!(concat!(env!("PUBLIC_FILES"), "/mapped.rs"))
}

spec fn native_alias<K:CwdKernel,I:PathIo>(rules:Rules,before:&Cwd<K>,after:&Cwd<K>,
    prior:&NativeFollow<I>,status:&NativeFollow<I>,answer:Option<Vec<u8>>) -> bool {
    &&& prior.extends(status)
    &&& before.live() == after.live()
    &&& cwd_capture(K::libc(),before.calls@,after.calls@,after.calls@.last().1)
    &&& alias(rules,after.calls@.last().1,prior,status,answer)
}

fn mapped_native<K:CwdKernel,I:PathIo>(
    paths: &PathPrefixMap, cwd_source: &mut Cwd<K>, status: &mut NativeFollow<I>,
) -> (result: Option<Vec<u8>>)
    requires old(status).connected(),
    ensures native_alias(paths.0.deep_view(),old(cwd_source),final(cwd_source),old(status),final(status),result),
{
    let result = mapped_working_directory(paths,cwd_source,status);
    proof { old(status).extend(status); }
    result
}

// A client may ask for the alias immediately after reading configuration.
// Invalid configuration has no cwd or metadata observations.
fn configured_alias<K:CwdKernel,I:PathIo>(
    environment:&mut impl Environment, cwd:&mut Cwd<K>, io:I,
) -> (r:(Result<Option<Vec<u8>>,public_values::Error>,NativeFollow<I>))
    ensures final(environment).reads() == old(environment).reads().push(
                (b"BUILD_PATH_PREFIX_MAP"@,final(environment).reads().last().1)),
        r.1.origin()==(K::libc().abi(),io),
        old(cwd).covers(&io) ==> final(cwd).covers(&r.1.io),
        match public_values::decoded(lookup(final(environment).reads().last().1,
            b"BUILD_PATH_PREFIX_MAP"@).unwrap_or(Seq::empty())) {
            Err(e) => r.0==Err(e) && *old(cwd)==*final(cwd) && r.1.io==io && r.1.samples().len()==0,
            Ok(rules) => r.0 matches Ok(path) && native_alias(rules,old(cwd),final(cwd),
                &NativeFollow::start(io,K::libc().abi()),&r.1,path),
        },
{
    let mut status = NativeFollow::new(io,cwd.kernel.target().architecture());
    let result = match PathPrefixMap::from_environment(environment) {
        Err(e) => Err(e),
        Ok(paths) => Ok(mapped_native(&paths,cwd,&mut status)),
    };
    (result,status)
}

fn same_file(a: &Stat, b: &Stat) -> (same: bool)
    ensures same == (a.dev == b.dev && a.ino == b.ino),
{
    include!(concat!(env!("PUBLIC_FILES"), "/same.rs"))
}

fn special_file<I:PathIo>(path: &[u8], status: &mut NativeFollow<I>) -> (special: bool)
    requires old(status).connected(),
    ensures old(status).extends(final(status)), final(status).samples().drop_last() == old(status).samples(),
        final(status).samples().len() == old(status).samples().len() + 1,
        final(status).samples().last().0 == path@,
        special == match final(status).samples().last().1.0 { Ok(info) => !info.regular, Err(_) => false },
{
    let result = include!(concat!(env!("PUBLIC_FILES"), "/special.rs"));
    proof {
        assert(old(status).samples().is_prefix_of(status.samples()));
        old(status).extend(status);
    }
    result
}

}
