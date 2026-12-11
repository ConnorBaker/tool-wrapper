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

}
