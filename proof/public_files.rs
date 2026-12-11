//! Dispatch the public file helpers through the shared native file laws.

use crate::artifact_exact_write::{
    Error,
    pwrite::{self, Scoped},
};
use crate::read_budget::{ReadSource, RegularFiles};
use crate::response_input::{
    self,
    response_open::{Namespace, Os, RegularInput},
};
use crate::response_stage::{Kernel, LinuxDescriptors};
use crate::{
    file_identity::{FileIdentity, same_identity},
    native_metadata::{Stat, file_identity, is_file, regular},
    path_coordinates::WorkingDirectory,
    remap::{self, mapped, mapped_directory},
};
use crate::{
    inputs, read_budget,
    staged::{self, OpenFile, Owners, Storage},
};

use std::sync::Arc;
use vstd::prelude::*;

verus! {

type Stage<K> = LinuxDescriptors<K>;
type Files<K> = Owners<Arc<Scoped<<K as Kernel>::File>>>;
type Reserved<K> = Result<(Vec<u8>, Scoped<<K as Kernel>::File>), Error>;

fn open_regular<N:Namespace>(io:&mut RegularInput<N>, path:&[u8]) -> (r:read_budget::OpenResult<RegularInput<N>>)
    requires old(io).events().len() == 0,
    ensures read_budget::opened::<RegularInput<N>>(final(io).events(),path@,match r {
        Ok((file,info)) => Ok((file.handle(),info)), Err(e) => Err(e),
    }), r matches Ok((file,_)) ==> file.state() is Open,
{
    include!(concat!(env!("RUST_RESPONSE_OPEN"), "/public_open.rs"))
}

fn anonymous_file<K:Kernel>(storage:&Stage<K>, name:&[u8]) -> (r:Result<Scoped<K::File>,Error>)
    ensures storage.creates(name,r),
        r matches Ok(file) ==> file.bytes().len() == 0 && file.offset() == 0 && file.close_on_exec(),
{
    include!(concat!(env!("RUST_RESPONSE_STAGE"), "/public_anonymous.rs"))
}

fn reserve<K:Kernel>(files:&mut Files<K>, storage:&mut Stage<K>, name:&[u8]) -> (r:Reserved<K>)
    ensures old(storage).releases().is_prefix_of(final(storage).releases()),
        inputs::reserved(old(storage),name,old(files).0@,final(files).0@,
            final(storage).releases().skip(old(storage).releases().len() as int),r),
{
    include!(concat!(env!("RUST_RESPONSE_STAGE"), "/public_reserve.rs"))
}

fn stage_rewrite<N:Namespace,K:Kernel,C:FnOnce(&[u8])->Result<Option<Vec<u8>>,Error>>(
    files:&mut Files<K>, reader:&mut RegularInput<N>, storage:&mut Stage<K>,
    name:&[u8], path:&[u8], rewrite:C,
) -> (r:Result<Option<Vec<u8>>,Error>)
    where N::Handle: response_input::Kernel<Error=Error>
    requires old(reader).events().len() == 0, forall|input:&[u8]| #[trigger] rewrite.requires((input,)),
    ensures old(storage).releases().is_prefix_of(final(storage).releases()),
        exists|remaining:usize, read:Result<Seq<u8>,Os<N>>|
            #[trigger] read_budget::read_result::<RegularInput<N>>(final(reader).events(),path@,usize::MAX,remaining,read)
            && inputs::edited(old(storage),name,final(storage).releases().skip(old(storage).releases().len() as int),
                old(files).0@,final(files).0@,read,rewrite,r),
{
    include!(concat!(env!("RUST_RESPONSE_STAGE"), "/public_rewrite.rs"))
}

fn stage<K:Kernel>(files:&mut Files<K>, storage:&mut Stage<K>, name:&[u8], contents:&[u8]) -> (r:Result<Vec<u8>,Error>)
    ensures staged::stored(old(files).0@,final(files).0@,contents@,r),
        old(storage).releases().is_prefix_of(final(storage).releases()),
        r matches Err(e) ==> staged::store_error(old(storage),name,contents@,e,
            final(storage).releases().skip(old(storage).releases().len() as int)),
        r is Ok ==> staged::store_success(old(storage),name,contents@,*final(files).0@.last(),
            final(storage).releases().skip(old(storage).releases().len() as int)),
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
type Sample<E> = (Bytes,Result<Stat,E>);

pub(crate) trait Follow {
    type Error;
    spec fn samples(&self) -> Seq<Sample<Self::Error>>;

    fn stat(&mut self, path: &[u8]) -> (reply: Result<Stat,Self::Error>)
        ensures final(self).samples() == old(self).samples().push((path@,reply));
}

spec fn bytes(path: Option<Vec<u8>>) -> Option<Bytes> {
    match path { Some(path) => Some(path@), None => None }
}

impl<S: Follow> remap::Directories for S {
    type Status = Result<Stat,S::Error>;

    closed spec fn samples(&self) -> Seq<Sample<S::Error>> { Follow::samples(self) }

    closed spec fn identity_of(status: Self::Status) -> Option<FileIdentity> {
        match status { Ok(s) => Some((s.dev,s.ino)), Err(_) => None }
    }

    fn identity(&mut self, path: &[u8]) -> (id: Option<FileIdentity>) {
        include!(concat!(env!("PUBLIC_FILES"), "/identity.rs"))
    }
}

struct PathPrefixMap(Vec<(Vec<u8>,Vec<u8>)>);

const ERANGE: i32 = 34;
type CwdSample = (usize, Result<Seq<u8>,i32>);

spec fn cwd_capture(before: Seq<CwdSample>, after: Seq<CwdSample>, report: Result<Seq<u8>,i32>) -> bool {
    &&& before.is_prefix_of(after)
    &&& after.len() > before.len()
    &&& after.last().1 == report
    &&& cwd_reports(after) == cwd_reports(before).push(report)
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

trait CwdKernel {
    spec fn calls(&self) -> Seq<CwdSample>;
    spec fn range_errors_left(&self) -> nat;

    fn allocate(&self, requested: usize) -> (capacity: usize)
        requires requested == 512,
        ensures capacity >= requested;

    fn getcwd(&mut self, capacity: usize) -> (response: Result<Vec<u8>,i32>)
        requires capacity >= 512,
        ensures final(self).calls() == old(self).calls().push((capacity,cwd_reply(response))),
            response == Err(ERANGE) ==> capacity < usize::MAX && final(self).range_errors_left() < old(self).range_errors_left(),
            response matches Ok(path) ==> path.len() < capacity && !path@.contains(0) &&
                crate::path_coordinates::clean_root(path@);

    fn grow(&self, capacity: usize, needed: usize) -> (next: usize)
        requires capacity < usize::MAX, needed == 1,
        ensures next > capacity;
}

struct Cwd<K> { kernel: K }

impl<K:CwdKernel> Cwd<K> {
    fn current_dir(&mut self) -> (result: Result<Vec<u8>,i32>)
        ensures cwd_capture(old(self).kernel.calls(),final(self).kernel.calls(),cwd_reply(result)),
            result matches Ok(path) ==> crate::path_coordinates::clean_root(path@),
    {
        let mut capacity = include!(concat!(env!("PUBLIC_FILES"), "/cwd-initial.rs"));
        let ghost prior = old(self).kernel.calls();
        let ghost start = prior.len() as int;
        loop
            invariant capacity >= 512, prior == old(self).kernel.calls(), start == prior.len(),
                prior.is_prefix_of(self.kernel.calls()),
                cwd_reports(self.kernel.calls()) == cwd_reports(prior),
                self.kernel.calls().len() > start ==> self.kernel.calls().last().0 < capacity,
                forall|i:int| start <= i < self.kernel.calls().len() ==>
                    #[trigger] self.kernel.calls()[i].1 == Err(ERANGE) &&
                    (i + 1 < self.kernel.calls().len() ==> self.kernel.calls()[i].0 < self.kernel.calls()[i+1].0),
            decreases self.kernel.range_errors_left(),
        {
            let ghost calls = self.kernel.calls();
            let reply = self.kernel.getcwd(capacity);
            proof {
                let log = self.kernel.calls();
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
        cwd_reports(self.kernel.calls())
    }

    fn current_dir(&mut self) -> Result<Vec<u8>,i32> { Cwd::current_dir(self) }
}


fn working_directory<S: Follow>(paths: &PathPrefixMap, cwd: &[u8], status: &mut S)
    -> (result: Option<Vec<u8>>)
    ensures
        old(status).samples().is_prefix_of(final(status).samples()),
        mapped_directory(mapped(paths.0.deep_view(),cwd@),
            remap::identities::<S>(final(status).samples().skip(old(status).samples().len() as int)),bytes(result)),
{
    include!(concat!(env!("PUBLIC_FILES"), "/directory.rs"))
}

fn mapped_working_directory<C: WorkingDirectory,S: Follow>(
    paths: &PathPrefixMap, cwd_source: &mut C, status: &mut S,
) -> (result: Option<Vec<u8>>)
    ensures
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
    ensures
        cwd_capture(old(cwd_source).kernel.calls(),final(cwd_source).kernel.calls(),
            final(cwd_source).kernel.calls().last().1),
        old(status).samples().is_prefix_of(final(status).samples()),
        match final(cwd_source).kernel.calls().last().1 {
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

fn special_file<S: Follow>(path: &[u8], status: &mut S) -> (special: bool)
    ensures final(status).samples().drop_last() == old(status).samples(),
        final(status).samples().len() == old(status).samples().len() + 1,
        final(status).samples().last().0 == path@,
        special == match final(status).samples().last().1 { Ok(info) => !regular(&info), Err(_) => false },
{
    include!(concat!(env!("PUBLIC_FILES"), "/special.rs"))
}

}
