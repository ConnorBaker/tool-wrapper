//! Admission and offset lookup for the common GNU, COFF and BSD archive layouts.
//!
//! The decisions come from the hash-checked object source. Inputs are the
//! positioned reads of retained headers and table bytes. A failed header read retains the cursor.
//! Classification uses the resolved name, which can differ from the inline
//! field, and the cursor skips the original declared size for stored members.

#[path = "archive_names.rs"]
mod names;
use crate::thin::PROBE_HEADERS;
use vstd::prelude::*;
use vstd::std_specs::cmp::PartialEqSpec;

verus! {

#[derive(Clone,Copy)]
struct Error(&'static str);
#[derive(Clone,Copy)]
enum ArchiveKind { Unknown, Gnu, Gnu64, Coff, Bsd, Bsd64 }
// Only real header reads charge the shipping retained-header budget.
#[derive(Clone,Copy)]
struct Boundary { offset:u64, probes:usize }
enum Members { Common {offset:Boundary,end_offset:u64} }
#[derive(Clone,Copy)]
struct Table<'a> { origin:u64, bytes:&'a[u8] }
#[derive(Clone,Copy)]
enum MemberHeader<'a> { Common(&'a [u8]) }
#[derive(Clone,Copy)]
struct Decoded<'a> { name:&'a [u8], header_file_size:u64, file_offset:u64, file_size:u64 }
#[derive(Clone,Copy)]
struct ArchiveMember<'a> { header:MemberHeader<'a>, name:&'a [u8], offset:u64, size:u64 }
#[derive(Clone,Copy)]
struct Read<T> { next:u64, result:Result<T,Error> }
trait ReadRegion<'a> {
    fn read_error(self, message:&'static str) -> (r:Result<&'a [u8],Error>);
}
impl<'a> ReadRegion<'a> for Result<&'a [u8],()> {
    fn read_error(self, message:&'static str) -> (r:Result<&'a [u8],Error>)
        ensures r == match self {Ok(b) => Ok(b), Err(_) => Err(Error(message))},
    { match self {Ok(b) => Ok(b), Err(_) => Err(Error(message))} }
}
trait Reader<'a>: Copy {
    spec fn region(&self, at:u64, len:u64) -> Result<&'a [u8],()>;
    fn read_bytes_at(self, at:u64, len:u64) -> (r:Result<&'a [u8],()>)
        ensures r == self.region(at,len), r matches Ok(bytes) ==> bytes.len() == len && at as int + len <= u64::MAX;
    fn read_bytes(self, offset:&mut u64, size:u64) -> (r:Result<&'a [u8],()>)
        ensures r == self.region(*old(offset),size), *final(offset) as int == *old(offset) as int + if r is Ok {size as int} else {0},
            r matches Ok(bytes) ==> bytes.len() == size,
    { include!(concat!(env!("OBJECT_ARCHIVE_FIELDS"), "/advance.rs")) }

}
trait ReadSize {
    fn read_error(self, message:&'static str) -> (r:Result<u64,Error>);
}
impl ReadSize for Option<u64> {
    fn read_error(self, message:&'static str) -> (r:Result<u64,Error>)
        ensures r == match self {Some(n) => Ok(n),None => Err(Error(message))},
    { self.ok_or(Error(message)) }
}

// Storage is a property of the resolved name. BSD inline names can change
// file_offset and file_size. The archive cursor skips the original header size.
spec fn observed<'a,R:Reader<'a>>(data:R, at:u64, names:Table<'a>, thin:bool) -> Read<ArchiveMember<'a>> {
    match data.region(at,60) {
        Err(()) => Read {next:at,result:Err(Error("Invalid archive member header"))},
        Ok(header) => after_header(data,at,header,names,thin),
    }
}
spec fn after_header<'a,R:Reader<'a>>(data:R, at:u64, header:&'a [u8], names:Table<'a>, thin:bool) -> Read<ArchiveMember<'a>> {
    let payload = (at as int + 60) as u64;
    match names::fields(data,header,payload,names) {
        Err(e) => Read {next:payload,result:Err(e)},
        Ok(f) => {
            let inline = !thin || f.name@ == b"/"@ || f.name@ == b"//"@ || f.name@ == b"/SYM64/"@;
            let end = payload as int + if inline {f.header_file_size as int} else {0};
            if end > u64::MAX { Read {next:payload,result:Err(Error("Archive member size is too large"))} }
            else {
                let next = end + if inline {f.header_file_size as int % 2} else {0};
                Read { next: if next > u64::MAX {u64::MAX} else {next as u64},
                    result: Ok(ArchiveMember {header:MemberHeader::Common(header),name:f.name,
                        offset:if inline {f.file_offset} else {0},size:f.file_size}) }
            }
        },
    }
}
impl<'a> ArchiveMember<'a> {
    fn name(&self) -> (r:&'a[u8]) ensures r == self.name {self.name}
    fn file_range(&self) -> (r:(u64,u64)) ensures r == (self.offset,self.size) { (self.offset,self.size) }
    fn is_thin(&self) -> (r:bool) ensures r == (self.offset == 0) { self.offset == 0 }

    spec fn payload<R:Reader<'a>>(&self, data:R) -> Result<Table<'a>,Error> {
        if self.offset == 0 { Ok(Table {origin:0,bytes:&[]}) } else {
            match data.region(self.offset,self.size) {
                Ok(bytes) => Ok(Table { origin:self.offset, bytes }),
                Err(_) => Err(Error("Archive member size is too large")),
            }
        }
    }
    fn data<R:Reader<'a>>(&self, data:R) -> (r:Result<Table<'a>,Error>)
        ensures r == self.payload(data),
            r matches Ok(t) ==> t.origin == self.offset && (self.offset != 0 ==> t.bytes.len() == self.size),
    {
        let bytes = self.payload_bytes(data)?;
        Ok(Table {origin:self.offset,bytes})
    }
    fn payload_bytes<R:Reader<'a>>(&self, data:R) -> (r:Result<&'a [u8],Error>)
        ensures match self.payload(data) {
            Ok(table) => r == Ok(table.bytes) && (self.offset != 0 ==> table.bytes.len() == self.size),
            Err(e) => r == Err(e),
        },
    { include!(concat!(env!("OBJECT_ARCHIVE_FIELDS"), "/data.rs")) }
    fn parse<R:Reader<'a>>(data:R, at:&mut u64, names:Table<'a>, thin:bool) -> (r:Result<ArchiveMember<'a>,Error>)
        ensures r == observed(data,*old(at),names,thin).result, *final(at) == observed(data,*old(at),names,thin).next,
    {
        broadcast use eq_views;
        let header = data.read_bytes(at,60).read_error("Invalid archive member header")?;
        let Decoded {name,header_file_size,file_size,file_offset} = names::decode(data,header,*at,names)?;
        assert((header_file_size & 1) as int == header_file_size as int % 2) by (bit_vector);
        let offset = at;
        include!(concat!(env!("OBJECT_ARCHIVE_FIELDS"), "/member_storage.rs"))
    }
}
type Probe<'a> = Read<Option<ArchiveMember<'a>>>;
struct SkipDebugList<R>(R);
struct ArchiveFile<'a,R> {
    kind: ArchiveKind,
    symbols: (u64,u64),
    names: Table<'a>,
    members: Members,
    data: SkipDebugList<R>,
    thin: bool,
    size: u64,
}

spec fn outcome<'a,R:Reader<'a>>(data:R, at:u64, names:Table<'a>, thin:bool, len:u64) -> Probe<'a> {
    let raw = observed(data,at,names,thin);
    if at < len { Probe {next:raw.next, result:match raw.result {Ok(m)=>Ok(Some(m)),Err(e)=>Err(e)}} }
    else { Probe {next:at,result:Ok(None)} }
}
fn present<T>(value:T) -> (r:Option<T>) ensures r == Some(value) { Some(value) }

fn parse_member<'a, R: Reader<'a>>(
    file: &ArchiveFile<'a, R>, cursor: &mut Boundary,
) -> (r: Result<Option<ArchiveMember<'a>>, Error>)
    requires old(cursor).offset < file.size ==> old(cursor).probes < PROBE_HEADERS,
    ensures ({let p = outcome(file.data.0,old(cursor).offset,file.names,file.thin,file.size);
            &&& r == p.result && final(cursor).offset == p.next && final(cursor).probes == old(cursor).probes + if old(cursor).offset < file.size {1int} else {0int} }),
{
    // Verus needs a named function when the upstream closure passes the
    // Some constructor as a value to Result::map.
    use self::present as Some;
    let len = file.size;
    let mut next = cursor.offset;
    let result = {
        let tail = &mut next;
        include!(concat!(env!("OBJECT_ARCHIVE_FIELDS"), "/probe.rs"))
    };
    let probes = if cursor.offset < len { cursor.probes+1 } else { cursor.probes };
    *cursor = Boundary {offset:next, probes};
    result
}
spec fn observations<'a,R:Reader<'a>>(data:R,start:u64,len:u64,thin:bool,empty:Table<'a>) -> Seq<Probe<'a>> {
    let first = outcome(data,start,empty,thin,len);
    let second = outcome(data,first.next,empty,thin,len);
    let third = outcome(data,second.next,empty,thin,len);
    // Only COFF's two linker members followed by a name table require
    // another probe. That probe must use the table just loaded.
    let names = match third.result {
        Ok(Some(m)) => match m.payload(data) {Ok(table) => table, Err(_) => empty},
        _ => empty,
    };
    let fourth = outcome(data,third.next,names,thin,len);
    seq![first,second,third,fourth]
}
spec fn named(probes:Seq<Probe>, i:int, name:Seq<u8>) -> bool {
    probes[i].result matches Ok(Some(m)) && m.name@ == name
}

spec fn format(probes:Seq<Probe>) -> ArchiveKind {
    let slash = named(probes,0,b"/"@);
    if slash && named(probes,1,b"/"@) {ArchiveKind::Coff}
    else if slash || named(probes,0,b"//"@) {ArchiveKind::Gnu}
    else if named(probes,0,b"/SYM64/"@) {ArchiveKind::Gnu64}
    else if named(probes,0,b"__.SYMDEF"@) || named(probes,0,b"__.SYMDEF SORTED"@) {ArchiveKind::Bsd}
    else if named(probes,0,b"__.SYMDEF_64"@) || named(probes,0,b"__.SYMDEF_64 SORTED"@) {ArchiveKind::Bsd64}
    else {ArchiveKind::Unknown}
}

// A format prefix consists of its linker headers, optional name table, and
// optional COFF EC symbols. The table read precedes COFF's fourth header read.
spec fn admitted<'a,R:Reader<'a>>(data:R, p:Seq<Probe<'a>>, start:u64, end:u64, empty:Table<'a>, r: Result<ArchiveFile<'a,R>,Error>) -> bool {
    let kind = format(p);
    let symbol_count = match kind {
        ArchiveKind::Coff => 2int,
        ArchiveKind::Gnu => if named(p,0,b"/"@) {1} else {0},
        ArchiveKind::Unknown => 0,
        _ => 1,
    };
    let supports_table = kind is Coff || kind is Gnu || kind is Gnu64;
    let table = supports_table && named(p,symbol_count,b"//"@);
    let after = symbol_count + if table {1int} else {0int};
    let first = after + if kind is Coff && named(p,after,b"/<ECSYMBOLS>/"@) {1int} else {0int};
    let probes = if kind is Coff {after+1}
        else if named(p,0,b"/"@) || kind is Gnu64 {2} else {1};
    let sym_range = if symbol_count == 0 {(0u64,0u64)} else {
        let m = p[symbol_count-1].result->Ok_0->Some_0; (m.offset,m.size)
    };
    let contents = if table {p[symbol_count].result->Ok_0->Some_0.payload(data)} else {Ok(empty)};
    match contents {
        Err(e) => r == Result::<ArchiveFile<'a,R>,Error>::Err(e),
        Ok(names) => match p[probes-1].result {
            Err(e) => r == Result::<ArchiveFile<'a,R>,Error>::Err(e),
            Ok(_) => r matches Ok(file) && {
                &&& file.kind == kind && file.names == names && file.symbols == sym_range
                &&& table ==> {
                    let chosen = p[symbol_count].result->Ok_0->Some_0;
                    &&& file.names.origin == chosen.offset
                    &&& chosen.offset != 0 ==> file.names.bytes.len() == chosen.size
                }
                &&& file.members matches Members::Common {offset,end_offset} && {
                    &&& offset.probes == first
                    &&& offset.offset == (if first == 0 { start } else {p[first-1].next})
                    &&& end_offset == end
                }
            },
        }
    }
}
// Connect vstd's bytewise PartialEq contract to equality of byte sequences.
broadcast proof fn eq_views<const N:usize>(name:&[u8], literal:&[u8;N])
    ensures #[trigger] <&[u8] as PartialEqSpec<&[u8;N]>>::eq_spec(&name,&literal) == (name@ == literal@),
{
    if <&[u8] as PartialEqSpec<&[u8;N]>>::eq_spec(&name,&literal) {
        assert(name@ =~= literal@);
    }
}
fn admit<'data, R: Reader<'data>>(
    data: R, start: u64, members_end_offset: u64, thin: bool, empty: Table<'data>,
) -> (r:Result<ArchiveFile<'data,R>,Error>)
    ensures admitted(data,observations(data,start,members_end_offset,thin,empty),start,members_end_offset,empty,r),
        r matches Ok(file) ==> file.data.0 == data && file.thin == thin,
{
    broadcast use eq_views;
    let mut tail = Boundary {offset:start,probes:0};
    let mut members_offset = tail;
    let mut file = ArchiveFile { kind:ArchiveKind::Unknown, symbols:(0,0), names:empty, size:members_end_offset,
        members:Members::Common {offset:tail,end_offset:0}, data:SkipDebugList(data), thin };
    include!(concat!(env!("OBJECT_ARCHIVE_FIELDS"), "/admission.rs"))
}
struct ArchiveOffset(u64);
impl<'a,R:Reader<'a>> ArchiveFile<'a,R> {
    fn member(&self, member:ArchiveOffset) -> (r:Result<ArchiveMember<'a>,Error>)
        ensures match self.members {
            Members::Common {offset,end_offset} => if offset.offset <= member.0 < end_offset {
                r == observed(self.data.0,member.0,self.names,self.thin).result
            } else { r == Err(Error("Invalid archive member offset")) },
        },
    {
        let Members::Common {offset,end_offset} = self.members;
        let offset = offset.offset;
        include!(concat!(env!("OBJECT_ARCHIVE_FIELDS"), "/lookup.rs"))
    }
}
}

verus! {
#[derive(Clone,Copy)]
struct Snapshot<'a> {
    size:u64, magic:&'a[u8], headers:&'a[crate::index::Indexed], table:&'a crate::index::Table,
    image:Ghost<Seq<u8>>,
}
impl<'a> Snapshot<'a> {
    #[verifier::type_invariant]
    spec fn backed(self) -> bool {
        &&& self.image@.len() == self.size
        &&& crate::index::ordered(self.headers@)
        &&& crate::index::snapshot(self.image@,self.magic@,self.headers@,self.table)
    }
}
impl<'a> Reader<'a> for Snapshot<'a> {
    spec fn region(&self, at:u64, len:u64) -> Result<&'a [u8],()> {
        if at as int + len <= self.size && crate::index::available(self.magic@.len(),self.headers@,self.table.start,self.table.bytes@.len(),at,len) {
            Ok(names::slice(self.image@.subrange(at as int,at+len)))
        } else {Err(())}
    }
    fn read_bytes_at(self, at:u64, len:u64) -> (r:Result<&'a [u8],()>)
    {
        proof { use_type_invariant(&self); }
        let found = crate::index::read_snapshot(self.size,self.magic,self.headers,self.table,at,len);
        proof { if let Some(bs) = found {assert(names::slice(bs@) == bs);} }
        found.ok_or(())
    }
}

impl<'a,R:Reader<'a>> ArchiveFile<'a,R> {
    spec fn candidate_at(&self, at:u64) -> Option<Seq<u8>> {
        let Members::Common {offset,end_offset} = self.members;
        if offset.offset <= at < end_offset {
            match observed(self.data.0,at,self.names,self.thin).result {
                Ok(m) if m.offset == 0 => Some(m.name@), _ => None,
            }
        } else {None}
    }
}
impl<'a,R:Reader<'a>> crate::thin::Members for ArchiveFile<'a,R> {
    closed spec fn candidates(&self) -> spec_fn(u64)->Option<Seq<u8>> { |at:u64| self.candidate_at(at) }
    fn candidate(&self, at:u64) -> (r:Option<&[u8]>) {
        crate::thin::external_name!(self,at)
    }
}

// Compose the shipping sparse reader and callback traversal with the pinned
// common-archive parser. The physical collection establishes these premises.
fn visit_snapshot<V:FnMut(&[u8])>(image:Ghost<Seq<u8>>, size:u64, magic:&[u8;8], headers:&[crate::index::Indexed],
    table:&crate::index::Table, visitor:&mut V) -> (r:bool)
    requires forall|cb:&mut V,arg:&[u8]| #[trigger] cb.requires((arg,)), image@.len() == size, magic@ == b"!<thin>\n"@, crate::index::ordered(headers@),
        crate::index::snapshot(image@,magic@,headers@,table),
    ensures ({
        let data = Snapshot {size,magic,headers,table,image};
        let empty = Table {origin:0,bytes:&[]};
        let p = observations(data,8,size,true,empty);
        exists|parsed:Result<ArchiveFile<Snapshot>,Error>|
            #[trigger] admitted(data,p,8,size,empty,parsed) && match parsed {
                Ok(file) => file.data.0 == data && file.thin &&
                  (exists|paths:Seq<Seq<u8>>| #[trigger] crate::thin::path_calls(*old(visitor),paths,*final(visitor)) &&
                    crate::thin::delivery(headers@,table,|at:u64| file.candidate_at(at),paths,r))
                  && r == crate::thin::paths_valid(headers@,table.bytes@,|at:u64| file.candidate_at(at)),
                Err(_) => !r && *final(visitor) == *old(visitor),
            }
    }),
{
    let data = Snapshot {size,magic,headers,table,image};
    let parsed = admit(data,8,size,true,Table {origin:0,bytes:&[]});
    let ghost witness = parsed;
    let result = match parsed {
        Ok(file) => crate::thin::dispatch(&file,headers,table,visitor),
        Err(_) => false,
    };
    proof { assert(admitted(data,observations(data,8,size,true,Table {origin:0,bytes:&[]}),8,size,Table {origin:0,bytes:&[]},witness)); }
    result
}
}
