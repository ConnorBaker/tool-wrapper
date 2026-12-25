//! Relate each staged publication operation to its native Linux observations.

use crate::artifact_admission as admission;
use crate::artifact_positioned_file::flag_call;
use crate::file_identity::{Entry, StatusSource, Version};
use crate::inheritance::DescriptorTable;
use crate::installed_open as installed;
use crate::native_artifact::{APPEND, Error};
use crate::native_commit::{
    Abi, Call, DescriptorKey, File, Observations, Reply, borrowed, carries_slots, current_slots,
    finished, released, sync_call, unchanged_slots,
};
use crate::native_direct_output::{PathIo, close_call, stat_at, stat_fd};
use crate::native_directory::has_slot;
use crate::native_fcntl::Target;
use crate::native_metadata::{describes, sampled};
use crate::publication::Lookup;
use std::{
    ffi::OsStr,
    fs::File as StdFile,
    io,
    os::{fd::AsRawFd, unix::ffi::OsStrExt},
    path::Path,
};
use vstd::prelude::*;

#[verus_verify]
#[path = "../../src/artifact/checked.rs"]
mod checked;

pub(super) use checked::edit_checked as checked_edit;

verus! {
pub(super) type History = Seq<(Call,Reply)>;

pub(crate) open spec fn looked_up<T>(result:Result<T,i32>) -> Lookup<T,Error> {
    match result {
        Ok(value) => Lookup::Present(value),
        Err(2) => Lookup::Missing(Error::Os(2)),
        Err(e) => Lookup::Failed(Error::Os(e)),
    }
}

pub(crate) fn lookup<T>(result:Result<T,i32>) -> (r:Lookup<T,Error>)
    ensures r == looked_up(result),
{
    match result {
        Ok(value) => Lookup::Present(value),
        Err(2) => Lookup::Missing(Error::Os(2)),
        Err(error) => Lookup::Failed(Error::Os(error)),
    }
}

pub(crate) open spec fn regular(raw:Reply) -> Result<bool,i32> {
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

pub(super) fn initial<I:PathIo>(io:&mut I,path:&[u8]) -> (r:Lookup<bool,Error>)
    ensures initially_examined(installed::abi(),path@,old(io).history(),final(io).history()),
        r == initial_observation(path@,final(io).history()), path@.contains(0) ==> r == Lookup::Failed(Error::Os(22)),
{
    lookup(installed_files::status_installed(io,StatusSource::Path(None,path,false)).map(Entry::is_regular))
}

}

verus! {

type EditResult = Result<Result<(),Error>,Error>;
pub(super) open spec fn retains<I:Observations>(before:&I, after:&I, fd:i32) -> bool {
    &&& carries_slots(before,after)
    &&& has_slot(current_slots(before),fd) ==>
        forall|i:int| before.history().len() <= i <= after.history().len() ==>
            borrowed(#[trigger] after.slots_at(i),fd,current_slots(before)[fd as u32].description)
}

pub(super) proof fn retain_loan<I:Observations>(before:&I, during:&I, after:&I, fd:i32)
    requires unchanged_slots(before,during) || retains(before,during,fd),
        unchanged_slots(during,after) || retains(during,after,fd),
        before.history().len() <= during.history().len() <= after.history().len(),
    ensures retains(before,after,fd),
{}

pub(super) open spec fn admitted<K:PathIo>(before:&K,after:&K,abi:Abi,file:File,size:u64,r:Result<u64,Error>) -> bool {
    &&& crate::native_commit::retains(before,after) && unchanged_slots(before,after)
    &&& admission::admitted(abi,before.history().len(),after.history(),file.descriptor,Some(size),r)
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
    abi:Abi,before:History,slots:DescriptorTable,end:&C::Io,archive:&C::Io,editor:C,file:File,version:Version,r:Result<(),Error>,
)
    requires edit_observed(abi,before,slots,end,file,version.size,editor,Ok(r)),
        crate::native_commit::retains(end,archive), describes(slots,file.descriptor,version.identity),
    ensures invocation(archive,editor,file,version,r),
{}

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
{}


#[verifier::prophetic]
pub(super) open spec fn edit_observed<C:Editor>(
    abi:Abi,before:History,slots:DescriptorTable,after:&C::Io,file:File,size:u64,editor:C,r:EditResult,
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
        Err(error) => editor.retired(at,after,Some(file)) &&
            admission::admitted(abi,before.len(),at.history(),file.descriptor,Some(size),Err(error)),
        Ok(reply) => admission::admitted(abi,before.len(),at.history(),file.descriptor,Some(size),Ok(size))
            && editor.performed(at,after,file,size,reply),
    }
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

pub(crate) mod installed_files {
    use super::*;
    use crate::{direct, installed_open as native, std_path::spelling};

    pub(crate) open spec fn trace_agrees<K:Observations>(actor:&K,state:native::State) -> bool {
        &&& native::well_formed(state)
        &&& state.0 == actor.history()
        &&& forall|i:int| 0 <= i < state.1.len() ==> state.1[i] == #[trigger] actor.slots_at(i)
    }

    pub(crate) fn sync_installed<K:PathIo>(actor:&mut K,file:&StdFile) -> (r:io::Result<()>)
        ensures r matches Err(error) ==> crate::std_wait::io_errno(&error) is Some,
            unchanged_slots(old(actor),final(actor)),
            finished(sync_call(native::abi(),native::slot(file)),old(actor).history(),final(actor).history(),
                crate::native_commit::unit_reply(native::convert(r)))
    {
        native::sync_file(file, actor.file_trace())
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
        project(native::open_file(Path::new(word),flags, actor.file_trace()))
    }

    pub(crate) fn open_generated<I:PathIo>(io:&mut I,target:Target,path:&[u8]) -> (r:Result<(StdFile,Entry),Error>)
        requires target.abi() == native::abi(),
        ensures crate::native_direct_output::opened(target.abi(),path@,old(io),final(io),r),
            crate::native_commit::retains(old(io),final(io)),
    {
        let word = OsStr::from_bytes(path);
        proof { crate::std_os_str::borrowed_argument(word); }
        project(native::open_generated(Path::new(word), io.file_trace()))
    }

    pub(crate) fn status_installed<K:PathIo>(actor:&mut K,source:StatusSource<'_>) -> (r:Result<Entry,i32>)
        ensures unchanged_slots(old(actor),final(actor)),
            source.recorded(current_slots(old(actor)),old(actor).history(),final(actor).history(),r),
    {
        raw(crate::file_identity::status(source, actor.file_trace()))
    }

    pub(crate) fn rename_installed<K:PathIo>(actor:&mut K,path:&[u8],parent:&StdFile,name:&[u8],exclusive:bool)
        -> (r:Result<(),i32>)
        ensures unchanged_slots(old(actor),final(actor)),
            native::changed_entry(native::abi(),path@,Some((native::slot(parent),name@,exclusive)),old(actor).history(),final(actor).history(),r),
    {
        raw(native::rename_file(path,parent,name,exclusive, actor.file_trace()))
    }

    pub(crate) fn unlink_installed<K:PathIo>(actor:&mut K,path:&[u8]) -> (r:Result<(),i32>)
        ensures unchanged_slots(old(actor),final(actor)),
            native::changed_entry(native::abi(),path@,None,old(actor).history(),final(actor).history(),r),
    {
        raw(native::unlink_file(path, actor.file_trace()))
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
        project(native::close_output(file,verus_exec_expr!(Ghost(target)), io.file_trace()))
    }

    pub(crate) fn retire_installed<K:PathIo>(actor:&mut K,file:StdFile)
        ensures crate::native_commit::retains(old(actor),final(actor)),
            final(actor).history() == old(actor).history().push((close_call(native::abi(),native::slot(&file)),final(actor).history().last().1)),
            released(current_slots(old(actor)),current_slots(final(actor)),native::slot(&file),final(actor).history().last().1),
            final(actor).history().last().1 == Reply::Done || (final(actor).history().last().1 matches Reply::Error(code) && 1<=code<=4095)
    {
        native::retire_file(file, actor.file_trace())
    }

}

}
