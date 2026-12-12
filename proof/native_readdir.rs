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

pub(super) open spec fn reclen(bytes:Seq<u8>,at:int)->u16 {
    vstd::bytes::spec_u16_from_le_bytes(bytes.subrange(at+16,at+18))
}

pub(super) open spec fn terminates(bytes:Seq<u8>,at:int,nul:int)->bool {
    &&& at+19<nul<at+reclen(bytes,at)
    &&& bytes[nul]==0
    &&& forall|i:int| at+19<=i<nul ==> #[trigger] bytes[i]!=0 && bytes[i]!=b'/'
}

pub(super) open spec fn name_end(bytes:Seq<u8>,at:int)->int {
    choose|nul:int| terminates(bytes,at,nul)
}

pub(super) open spec fn framed(bytes:Seq<u8>,at:int)->bool {
    &&& 0<=at && at%8==0 && 24<=reclen(bytes,at) && reclen(bytes,at)%8==0
    &&& at+reclen(bytes,at)<=bytes.len()
    &&& exists|nul:int| terminates(bytes,at,nul)
}

// A successful syscall supplies complete records in the returned extent.
// Padding is never loaded. The view's padding positions carry no claims
// about whether Linux initialized the corresponding memory.
pub(super) closed spec fn block(bytes:Seq<u8>,at:int)->bool
    decreases bytes.len()-at,
{
    at==bytes.len() || (framed(bytes,at) && block(bytes,at+reclen(bytes,at)))
}

proof fn head(bytes:Seq<u8>,at:int)
    requires block(bytes,at), at<bytes.len(),
    ensures framed(bytes,at), block(bytes,at+reclen(bytes,at)), terminates(bytes,at,name_end(bytes,at)),
{
    reveal_with_fuel(block,1);
}

pub(super) open spec fn record(bytes:Seq<u8>,at:int,r:Record)->bool {
    &&& r.inode==vstd::bytes::spec_u64_from_le_bytes(bytes.subrange(at,at+8))
    &&& r.tell as u64==vstd::bytes::spec_u64_from_le_bytes(bytes.subrange(at+8,at+16))
    &&& r.reclen==reclen(bytes,at) && r.dtype==bytes[at+18]
    &&& r.name@==bytes.subrange(at+19,name_end(bytes,at))
}

pub(super) open spec fn request(target:Target,fd:i32,allocation:usize)->Request {
    Request {fd, number:if target.abi() is Arm {61} else {217},
        count:if target is Gnu && allocation>MAX_COUNT {MAX_COUNT} else {allocation} }
}

// The finite unread input is split between the libc buffer and future
// batches. A kernel error can stop the scan before all rows are returned.
pub(super) type Row = (Seq<u8>,u8);

pub(super) closed spec fn buffered(bytes:Seq<u8>,at:int)->Seq<Row>
    decreases bytes.len()-at,
{
    if framed(bytes,at) {
        seq![(bytes.subrange(at+19,name_end(bytes,at)),bytes[at+18])]
            + buffered(bytes,at+reclen(bytes,at))
    } else { Seq::empty() }
}

pub(super) open spec fn unread<S:ScanState>(io:S)->Seq<Row> {
    let cursor=io.cursor();
    if cursor.offset<cursor.size { buffered(io.initialized(),cursor.offset as int)+io.future() }
    else { io.future() }
}

pub(super) trait ScanState: Sized {
    spec fn future(&self)->Seq<Row>;
    type World;
    spec fn world(&self)->Self::World;
    spec fn key(&self)->usize;
    fn handle(&self)->(key:usize) ensures key==self.key();
    spec fn cursor(&self)->Cursor;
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
            final(self).future()==old(self).future(), final(self).initialized()==old(self).initialized(), final(self).history()==old(self).history(), final(self).error()==e;
    // Linux writes a single complete batch into this stream's allocation.
    // This port leaves the DIR extent and buffered index for libc to update.
    fn getdents(&mut self,request:Request)->(word:i64)
        requires request==self::request(old(self).libc(),old(self).descriptor(),old(self).allocation()),
            old(self).cursor().offset==old(self).cursor().size, 0<request.count<=old(self).allocation(),
        ensures -4095<=word<=i32::MAX, same_stream(*old(self),*final(self)),
            final(self).cursor()==old(self).cursor(), final(self).error()==old(self).error(),
            final(self).history()==old(self).history().push((request,word)),
            word>0 ==> word<=request.count && final(self).initialized().len()==word && block(final(self).initialized(),0)
                && old(self).future()==buffered(final(self).initialized(),0)+final(self).future(),
            word<=0 ==> final(self).future()==old(self).future(),
            word==0 || word==-(ENOENT as int) ==> old(self).future().len()==0;
    fn store(&mut self,cursor:Cursor)
        ensures same_stream(*old(self),*final(self)), final(self).cursor()==cursor,
            final(self).future()==old(self).future(), final(self).initialized()==old(self).initialized(), final(self).history()==old(self).history(),
            final(self).error()==old(self).error();
    // Raw access to the admitted DIR buffer. A field borrow entails only
    // this exact initialized span, even if the ABI's declared struct is wider.
    fn load<const N:usize>(&self,at:usize)->(r:[u8;N])
        requires self.cursor().size<=self.allocation(),
            self.initialized().len()==self.cursor().size,
            framed(self.initialized(),self.cursor().offset as int),
            self.cursor().offset<=at,
            at+N<=name_end(self.initialized(),self.cursor().offset as int)+1,
        ensures r@==self.initialized().subrange(at as int,at+N);

}

pub(super) open spec fn same_stream<R:ScanState>(before:R,after:R)->bool {
    &&& before.descriptor()==after.descriptor() && before.allocation()==after.allocation()
    &&& before.libc()==after.libc() && before.world()==after.world()
    &&& before.key()==after.key()
}

pub(super) open spec fn same_buffer<R:ScanState>(before:R,after:R)->bool {
    &&& before.key()==after.key() && before.descriptor()==after.descriptor() && before.allocation()==after.allocation()
    &&& before.libc()==after.libc() && before.cursor()==after.cursor()
    &&& before.initialized()==after.initialized() && before.history()==after.history() && before.future()==after.future()
}

pub(super) open spec fn valid<R:ScanState>(io:R)->bool {
    let pos=io.cursor();
    &&& io.descriptor()>=0 && 0<io.allocation()
    &&& io.libc() is Musl ==> io.allocation()==2048
    &&& pos.offset<=pos.size<=io.allocation()
    &&& pos.offset<pos.size ==> io.initialized().len()==pos.size && block(io.initialized(),pos.offset as int)
}

pub(super) open spec fn result<R:ScanState>(before:R,after:R,r:Option<Record>)->bool {
    let prev=before.cursor();
    let end=after.cursor();
    &&& same_stream(before,after) && valid(after)
    &&& match r {
        Some(row) => unread(before)==seq![(row.name@,row.dtype)]+unread(after),
        None => unread(after)==unread(before)
            && (before.error()==0 && after.error()==0 ==> unread(before).len()==0),
    }
    &&& if prev.offset<prev.size {
        &&& after.history()==before.history() && after.initialized()==before.initialized()
        &&& after.error()==before.error() && end.size==prev.size
        &&& r matches Some(row) && record(before.initialized(),prev.offset as int,row)
            && end.offset==prev.offset+row.reclen
    } else {
        let (_,word)=after.history().last();
        &&& after.history()==before.history().push((request(before.libc(),before.descriptor(),before.allocation()),word))
        &&& if word>0 {
            &&& end.size==word && after.error()==before.error()
            &&& r matches Some(row) && record(after.initialized(),0,row)
                && end.offset==row.reclen
        } else {
            &&& r is None && end==prev
            &&& after.error()==if word==0 || word==-(ENOENT as int) {before.error()} else {(-word) as i32}
        }
    }
    &&& r matches Some(row) ==> end.tell==row.tell
        && 0<row.name@.len() && !row.name@.contains(0u8) && !row.name@.contains(b'/')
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
        final(io).future()==old(io).future(), final(io).initialized()==old(io).initialized(), final(io).history()==old(io).history(),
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
        final(io).future()==old(io).future(), final(io).initialized()==old(io).initialized(), final(io).history()==old(io).history(),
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

#[verifier::loop_isolation(false)]
fn load_record<R:Reader>(io:&R,target:Target,offset:usize)->(r:Record)
    requires offset==io.cursor().offset, offset<io.cursor().size<=io.allocation(),
        io.initialized().len()==io.cursor().size, block(io.initialized(),offset as int),
    ensures record(io.initialized(),offset as int,r), 0<r.name@.len(),
        !r.name@.contains(0u8), !r.name@.contains(b'/'),
{
    let at=match target {
        Target::Gnu(_)=>pinned!("gnu-base"),
        Target::Musl(_)=>pinned!("musl-base"),
    };
    let offsets: (usize,usize,usize,usize,usize)=match target {
        Target::Gnu(_)=>pinned!("gnu-layout"),
        Target::Musl(_)=>pinned!("musl-layout"),
    };
    proof { head(io.initialized(),at as int); }
    let inode=u64::from_le_bytes(io.load::<8>(at+offsets.0));
    let tell_word=u64::from_le_bytes(io.load::<8>(at+offsets.1));
    let tell=tell_word as i64;
    assert(tell as u64==tell_word) by (bit_vector) requires tell==tell_word as i64;
    let reclen=u16::from_le_bytes(io.load::<2>(at+offsets.2));
    let dtype=io.load::<1>(at+offsets.3)[0];

    let mut pos=at+offsets.4;
    let mut name=Vec::new();
    let ghost end=name_end(io.initialized(),at as int);
    loop
        invariant
            offset==io.cursor().offset, io.cursor().size<=io.allocation(),
            io.initialized().len()==io.cursor().size,
            framed(io.initialized(),at as int), terminates(io.initialized(),at as int,end),
            at==offset, at+19<=pos<=end, end+1<=io.cursor().size,
            name@==io.initialized().subrange(at+19,pos as int),
        decreases end-pos,
    {
        let byte=io.load::<1>(pos)[0];
        if byte==0 {
            assert(pos==end);
            proof {
                assert forall|k:int| 0<=k<name@.len() implies #[trigger] name@[k]!=0 && name@[k]!=b'/' by {
                    assert(name@[k]==io.initialized()[at+19+k]);
                }
            }
            return Record { reclen,tell,inode,dtype,name };
        }
        assert(pos<end);
        name.push(byte);
        assert(name@ =~= io.initialized().subrange(at+19,pos+1));
        pos+=1;
    }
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
    assert(unread(*old(io))==unread(*io));
    let row=load_record(io,target,pos.offset);
    proof { head(io.initialized(),pos.offset as int); }
    let next=step(target,pos,&row);
    io.store(next);
    proof {
        let bytes=io.initialized();
        let at=pos.offset as int;
        reveal_with_fuel(buffered,2);
        if next.offset==next.size {
            assert(buffered(bytes,next.offset as int) =~= Seq::<Row>::empty());
        }
        assert(unread(*old(io)) =~= seq![(row.name@,row.dtype)]+unread(*io));
    }
    Some(row)
}

}
