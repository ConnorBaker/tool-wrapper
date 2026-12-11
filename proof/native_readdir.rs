//! The returning getdents64 and buffered record step shared by GNU and musl.

use crate::{native_commit::Abi, native_fcntl::Target, native_pipes::gnu_return};
use vstd::prelude::*;

macro_rules! pinned {
    ($name:literal) => {
        include!(concat!(env!("NATIVE_DIRSTREAM"), "/readdir-", $name, ".rs"))
    };
}

verus! {

pub(super) const MAX_COUNT: usize = i32::MAX as usize;
pub(super) const ENOENT:i32 = 2;

pub(super) struct Request {
    pub fd:i32,
    pub number:u32,
    pub count:usize,
}

#[derive(Clone,Copy)]
pub(super) struct Cursor {
    pub offset:usize,
    pub size:usize,
    pub tell:i64,
}

pub(super) struct Record {
    pub reclen:u16,
    pub tell:i64,
    pub inode:u64,
    pub dtype:u8,
    pub name:Vec<u8>,
}

pub(super) type Records=Map<usize,Record>;

// The kernel writes aligned linux_dirent64 records into the live buffer.
// The typed libc view is tied to the initialized byte prefix. Record padding
// is irrelevant to the C-string name and the four typed header fields.
pub(super) open spec fn block(bytes:Seq<u8>,records:Records,size:usize)->bool {
    &&& bytes.len()==size && size>0 && records.contains_key(0)
    &&& forall|at:usize| #[trigger] records.contains_key(at) ==> {
        let r=records[at];
        let next=at+r.reclen;
        let name_start=at+19;
        let name_end=name_start+r.name@.len();
        &&& at%8==0 && r.reclen>=24 && r.reclen%8==0
        &&& next<=size && (next<size ==> records.contains_key(next as usize))
        &&& 0<r.name@.len() && name_end<next
        &&& !r.name@.contains(0) && !r.name@.contains(b'/')
        &&& r.inode==vstd::bytes::spec_u64_from_le_bytes(bytes.subrange(at as int,at+8))
        &&& r.tell as u64==vstd::bytes::spec_u64_from_le_bytes(bytes.subrange(at+8,at+16))
        &&& r.reclen==vstd::bytes::spec_u16_from_le_bytes(bytes.subrange(at+16,at+18))
        &&& r.dtype==bytes[at+18] && r.name@==bytes.subrange(name_start,name_end) && bytes[name_end]==0
    }
}

pub(super) open spec fn request(target:Target,fd:i32,allocation:usize)->Request {
    Request {fd, number:if target.abi() is Arm {61} else {217},
        count:if target is Gnu && allocation>MAX_COUNT {MAX_COUNT} else {allocation} }
}

pub(super) trait ScanState: Sized {
    type World;
    spec fn world(&self)->Self::World;
    spec fn key(&self)->usize;
    fn handle(&self)->(key:usize) ensures key==self.key();
    spec fn cursor(&self)->Cursor;
    spec fn records(&self)->Records;
    spec fn initialized(&self)->Seq<u8>;
    spec fn allocation(&self)->usize;
    spec fn descriptor(&self)->i32;
    spec fn libc(&self)->Target;
    spec fn history(&self)->Seq<(Request,i64)>;
    spec fn error(&self)->i32;
}

pub(super) trait Reader: ScanState {
    fn position(&self)->(r:(Cursor,i32,usize,Target))
        ensures r==(self.cursor(),self.descriptor(),self.allocation(),self.libc());
    fn errno(&self)->(r:i32) ensures r==self.error();
    fn set_errno(&mut self,e:i32)
        ensures same_stream(*old(self),*final(self)), final(self).cursor()==old(self).cursor(),
            final(self).initialized()==old(self).initialized(), final(self).records()==old(self).records(), final(self).history()==old(self).history(), final(self).error()==e;
    // Linux writes a single complete batch into this stream's allocation.
    // This port leaves the DIR extent and buffered index for libc to update.
    fn getdents(&mut self,request:Request)->(word:i64)
        requires request==self::request(old(self).libc(),old(self).descriptor(),old(self).allocation()),
            old(self).cursor().offset==old(self).cursor().size, 0<request.count<=old(self).allocation(),
        ensures -4095<=word<=i32::MAX, same_stream(*old(self),*final(self)),
            final(self).cursor()==old(self).cursor(), final(self).error()==old(self).error(),
            final(self).history()==old(self).history().push((request,word)),
            word>0 ==> word<=request.count && block(final(self).initialized(),final(self).records(),word as usize);
    fn store(&mut self,cursor:Cursor)
        ensures same_stream(*old(self),*final(self)), final(self).cursor()==cursor,
            final(self).initialized()==old(self).initialized(), final(self).records()==old(self).records(), final(self).history()==old(self).history(),
            final(self).error()==old(self).error();
    // Read the 64-bit dirent header and the name at this exact buffer address.
    // The block and offset proof below establishes the initialized range.
    fn load_record(&self,offset:usize)->(r:Record)
        requires offset==self.cursor().offset, offset<self.cursor().size<=self.allocation(),
            self.records().contains_key(offset), block(self.initialized(),self.records(),self.cursor().size),
        ensures r==self.records()[offset];
}

pub(super) open spec fn same_stream<R:ScanState>(before:R,after:R)->bool {
    &&& before.descriptor()==after.descriptor() && before.allocation()==after.allocation()
    &&& before.libc()==after.libc() && before.world()==after.world()
    &&& before.key()==after.key()
}

pub(super) open spec fn same_buffer<R:ScanState>(before:R,after:R)->bool {
    &&& before.descriptor()==after.descriptor() && before.allocation()==after.allocation()
    &&& before.libc()==after.libc() && before.cursor()==after.cursor() && before.key()==after.key()
    &&& before.initialized()==after.initialized() && before.records()==after.records() && before.history()==after.history()
}

pub(super) open spec fn valid<R:ScanState>(io:R)->bool {
    let pos=io.cursor();
    &&& io.descriptor()>=0 && 0<io.allocation()
    &&& io.libc() is Musl ==> io.allocation()==2048
    &&& pos.offset<=pos.size<=io.allocation()
    &&& pos.offset<pos.size ==> block(io.initialized(),io.records(),pos.size) && io.records().contains_key(pos.offset)
}

pub(super) open spec fn result<R:ScanState>(before:R,after:R,r:Option<Record>)->bool {
    let prev=before.cursor();
    let end=after.cursor();
    &&& same_stream(before,after) && valid(after)
    &&& if prev.offset<prev.size {
        &&& after.history()==before.history() && after.initialized()==before.initialized() && after.records()==before.records()
        &&& after.error()==before.error() && end.size==prev.size
        &&& r==Some(before.records()[prev.offset])
        &&& end.offset==prev.offset+before.records()[prev.offset].reclen
    } else {
        let (_,word)=after.history().last();
        &&& after.history()==before.history().push((request(before.libc(),before.descriptor(),before.allocation()),word))
        &&& if word>0 {
            &&& end.size==word && end.offset==after.records()[0usize].reclen
            &&& r==Some(after.records()[0usize]) && after.error()==before.error()
        } else {
            &&& r is None && end==prev
            &&& after.error()==if word==0 || word==-(ENOENT as int) {before.error()} else {(-word) as i32}
        }
    }
    &&& r matches Some(row) ==> end.tell==row.tell
    &&& r matches Some(row) ==> row.name@.len()>0 &&
        !row.name@.contains(0u8) && !row.name@.contains(b'/')
}

fn words(target:Target,fd:i32,allocation:usize)->(r:Request)
    ensures r==request(target,fd,allocation),
{
    let opcode=match target {
        Target::Gnu(Abi::Arm)|Target::Musl(Abi::Arm)=>pinned!("aarch64"),
        Target::Gnu(Abi::X86)|Target::Musl(Abi::X86)=>pinned!("x86_64"),
    };
    let count=match target {Target::Gnu(_)=>pinned!("gnu-count"),Target::Musl(_)=>allocation};
    Request {fd,number:opcode,count}
}

fn gnu_refill<R:Reader>(io:&mut R,raw:i64,saved:i32)->(n:Option<usize>)
    requires -4095<=raw<=i32::MAX, saved==old(io).error(),
    ensures same_stream(*old(io),*final(io)), final(io).cursor()==old(io).cursor(),
        final(io).initialized()==old(io).initialized(), final(io).records()==old(io).records(), final(io).history()==old(io).history(),
        n==(if raw>0 {Some(raw as usize)} else {None}),
        final(io).error()==if raw>=0 || raw==-(ENOENT as int) {saved} else {(-raw) as i32},
{
    let (word,error)=gnu_return(raw);
    if word == -1 {io.set_errno(error);}
    pinned!("gnu-end")
}

fn musl_refill<R:Reader>(io:&mut R,raw:i64)->(n:Option<usize>)
    requires -4095<=raw<=i32::MAX,
    ensures same_stream(*old(io),*final(io)), final(io).cursor()==old(io).cursor(),
        final(io).initialized()==old(io).initialized(), final(io).records()==old(io).records(), final(io).history()==old(io).history(),
        n==(if raw>0 {Some(raw as usize)} else {None}),
        final(io).error()==if raw>=0 || raw==-(ENOENT as int) {old(io).error()} else {(-raw) as i32},
{
    let word=raw as i32;
    pinned!("musl-end")
}

fn step(target:Target,loc:Cursor,row:&Record)->(r:Cursor)
    requires loc.offset+row.reclen<=loc.size,
        target is Musl ==> loc.size<=i32::MAX,
    ensures r.size==loc.size, r.offset==loc.offset+row.reclen, r.tell==row.tell,
{
    match target {Target::Gnu(_)=>pinned!("gnu-advance"),Target::Musl(_)=>pinned!("musl-advance")}
}

pub(super) fn read<R:Reader>(io:&mut R)->(r:Option<Record>)
    requires valid(*old(io)),
    ensures result(*old(io),*final(io),r),
{
    let (mut pos,fd,allocation,target)=io.position();
    let prior=io.errno();
    if pos.offset>=pos.size {
        let ask=words(target,fd,allocation);
        let raw=io.getdents(ask);
        let count=match target {
            Target::Gnu(_)=>gnu_refill(io,raw,prior),
            Target::Musl(_)=>musl_refill(io,raw),
        };
        let size=match count {Some(n)=>n,None=>return None};
        pos=Cursor {offset:0,size,tell:pos.tell};
        io.store(pos);
    }
    let row=io.load_record(pos.offset);
    proof { assert(io.records().contains_key(pos.offset)); }
    let next=step(target,pos,&row);
    io.store(next);
    Some(row)
}

}
