//! Public observations of a response error, including a failed formatter.
use crate::inputs::RewriteError;
use crate::issue::GrammarError;
use crate::load::{FileError, LoadError};
use crate::quoted_path::{self as quote, observed};
use crate::read_budget::ReadError;
use crate::staged::{StageError, StoreError};
use vstd::prelude::*;

verus! {
broadcast use vstd::seq_lib::group_seq_properties;

// Unix OsStr and Path views preserve the borrowed bytes. Upcasting to
// dyn Error preserves the borrowed cause.
fn borrowed<T:?Sized>(v:&T) -> (r:&T) ensures r==v, { v }

// Keep all undeclared standard kinds distinct through the opaque K.
pub(crate) enum Category<K> {
    Other, InvalidData, InvalidInput, FileTooLarge, WriteZero, OutOfMemory, Interrupted, Remaining(K),
}
pub(crate) type Diagnostic<E> = crate::issue::Cause<E,E,E,E>;

// The packed branch must round-trip any u32 discriminant. NonNull
// preserves the address and from_prim recognizes the original kind.
#[verifier::inline]
pub(crate) open spec fn simple_round_trip(kind:u32)->bool {
    include!(concat!(env!("RUST_RESPONSE_STREAM"),"/simple_bits.rs"))
}

// The direct get_ref observer stops at the outer payload. StringError
// records the literal bytes copied by String::from.
// Other leaves the code and category opaque for unrelated errors.
pub(crate) enum Payload<E> { Response(Diagnostic<E>), Read(ReadError<E>), StringError(&'static [u8]) }
pub(crate) enum Data<E,K> {
    Simple(Category<K>), Custom((Category<K>,Payload<E>)),
    SimpleMessage((Category<K>,Seq<u8>)), Other(Option<i32>,Category<K>),
}
pub(crate) open spec fn string_bytes<E>(p:Payload<E>) -> Option<Seq<u8>> {
    if let Payload::StringError(text)=p { Some(text@) } else { None }
}
pub(crate) open spec fn observations<E,K>(data:Data<E,K>)->(Option<i32>,Option<Payload<E>>,Category<K>,Option<Seq<u8>>) {
    match data {
        Data::Other(code,k) => (code,None,k,None),
        Data::SimpleMessage(msg) => include!(concat!(env!("RUST_RESPONSE_STREAM"),"/simplemessage.rs")),
        Data::Simple(kind) => include!(concat!(env!("RUST_RESPONSE_STREAM"),"/simple.rs")),
        Data::Custom(custom) => include!(concat!(env!("RUST_RESPONSE_STREAM"),"/custom.rs")),
    }
}

pub(crate) open spec fn pointer_round_trip(p:u64,boxed:bool)->bool {
    include!(concat!(env!("RUST_RESPONSE_STREAM"),"/pointer_bits.rs"))
}

// On return, ownership transfers and static references preserve live
// aligned objects, provenance and dynamic type. The selected arm requires
// the packed address and tag proof for every permitted pointer.
pub(crate) trait NativeError: Sized {
    type Rest;
    spec fn data(&self)->Data<Self,Self::Rest>;
    spec fn discriminant(kind:Category<Self::Rest>) -> u32;
    spec fn simple(kind:Category<Self::Rest>) -> Self;
    fn pack_simple(kind:Category<Self::Rest>) -> (e:Self)
        requires simple_round_trip(Self::discriminant(kind)),
        ensures e==Self::simple(kind), e.data()==Data::Simple(kind);

    fn new_simple_message(msg:Ghost<(Category<Self::Rest>,Seq<u8>)>) -> (e:Self)
        requires forall|p:u64| #[trigger] pointer_round_trip(p,false),
        ensures e.data()==Data::SimpleMessage(msg@);

    fn new_custom(custom:(Category<Self::Rest>,Payload<Self>)) -> (e:Self)
        requires forall|p:u64| #[trigger] pointer_round_trip(p,true),
        ensures e.data()==Data::Custom(custom);

    fn read_code(&self) -> (code:Option<i32>) ensures code==observations(self.data()).0;
    fn read_kind(&self) -> (k:Category<Self::Rest>) ensures k==observations(self.data()).2;
}

pub(crate) trait IoDiagnostic: NativeError {
    fn raw_os_error(&self) -> (code:Option<i32>) ensures code==self.raw_errno();
    fn kind(&self) -> (k:Category<Self::Rest>) ensures k==self.category();
    spec fn raw_errno(&self) -> Option<i32>;
    spec fn category(&self) -> Category<Self::Rest>;
    spec fn payload(&self) -> Option<Diagnostic<Self>>;
    spec fn read_payload(&self) -> Option<ReadError<Self>>;
    // Standard literal Display bytes. Unrelated, opaque errors leave
    // get_ref().is_some() unknown. An OS code identifies the Os arm.
    spec fn message(&self) -> Option<Seq<u8>>;
    spec fn has_ref(&self) -> Option<bool>;
    fn new_simple(kind:Category<Self::Rest>) -> (e:Self)
        requires simple_round_trip(Self::discriminant(kind)),
        ensures e==Self::simple(kind), e.category()==kind, e.raw_errno() is None,
            e.has_ref()==Some(false), e.message() is None,
            e.payload() is None, e.read_payload() is None;
    fn new(k:Category<Self::Rest>,error:Diagnostic<Self>) -> (r:Self)
        ensures r.category()==k, r.payload()==Some(error), r.read_payload() is None, r.raw_errno() is None;
    fn new_read(k:Category<Self::Rest>,error:ReadError<Self>) -> (r:Self)
        ensures r.category()==k, r.read_payload()==Some(error), r.payload() is None, r.raw_errno() is None;
}
impl<E:NativeError> IoDiagnostic for E {
    open spec fn message(&self) -> Option<Seq<u8>> { observations(self.data()).3 }
    open spec fn has_ref(&self) -> Option<bool> {
        if self.data() matches Data::Other(None,_) { None } else { Some(observations(self.data()).1 is Some) }
    }
    fn new_simple(kind:Category<Self::Rest>) -> Self { Self::pack_simple(kind) }
    fn new(k:Category<Self::Rest>,error:Diagnostic<Self>) -> Self { boxed(k,Payload::Response(error)) }
    fn new_read(k:Category<Self::Rest>,error:ReadError<Self>) -> Self { boxed(k,Payload::Read(error)) }
    fn raw_os_error(&self)->Option<i32> { self.read_code() }
    fn kind(&self)->Category<Self::Rest> { self.read_kind() }
    open spec fn raw_errno(&self) -> Option<i32> { observations(self.data()).0 }
    open spec fn category(&self) -> Category<Self::Rest> { observations(self.data()).2 }
    open spec fn payload(&self) -> Option<Diagnostic<Self>> {
        if let Some(Payload::Response(d))=observations(self.data()).1 { Some(d) } else { None }
    }
    open spec fn read_payload(&self) -> Option<ReadError<Self>> {
        if let Some(Payload::Read(d))=observations(self.data()).1 { Some(d) } else { None }
    }
}

fn boxed<E:NativeError>(kind:Category<E::Rest>,error:Payload<E>) -> (r:E)
    ensures r.data()==Data::Custom((kind,error)),
{
    proof { pointer_tags(true); }
    include!(concat!(env!("RUST_RESPONSE_STREAM"),"/new_custom.rs"))
}

proof fn pointer_tags(boxed:bool)
    ensures forall|p:u64| #[trigger] pointer_round_trip(p,boxed),
{
    assert forall|p:u64| #[trigger] pointer_round_trip(p,boxed) by {
        assert(pointer_round_trip(p,boxed)) by (bit_vector);
    }
}

pub(crate) open spec fn literal<E:IoDiagnostic>(e:E,kind:Category<E::Rest>,boxed:bool,text:Seq<u8>) -> bool {
    &&& e.category()==kind && e.has_ref()==Some(boxed) && e.message()==Some(text)
    &&& e.raw_errno() is None && e.payload() is None && e.read_payload() is None
}

pub(crate) trait Literal: IoDiagnostic {
    fn from_static(kind:Category<Self::Rest>,text:&'static [u8]) -> (e:Self)
        ensures literal(e,kind,true,text@);
    fn constant(msg:Ghost<(Category<Self::Rest>,Seq<u8>)>) -> (e:Self)
        ensures literal(e,msg@.0,false,msg@.1);
}
impl<E:NativeError> Literal for E {
    fn from_static(kind:Category<Self::Rest>,text:&'static [u8]) -> Self {
        boxed(kind,include!(concat!(env!("RUST_RESPONSE_STREAM"),"/string.rs")))
    }
    fn constant(msg:Ghost<(Category<Self::Rest>,Seq<u8>)>) -> Self {
        proof { pointer_tags(false); }
        include!(concat!(env!("RUST_RESPONSE_STREAM"),"/constant.rs"))
    }
}

// Kernel errors and literal rejections cannot impersonate a typed wrapper.
pub(crate) proof fn disjoint_payloads<E:NativeError>(e:E)
    ensures e.raw_errno() is Some ==> e.has_ref()==Some(false) && e.message() is None,
            e.payload() is Some || e.read_payload() is Some ==> e.has_ref()==Some(true),
            e.raw_errno() is Some || e.message() is Some ==> e.payload() is None && e.read_payload() is None,
            e.payload() is Some ==> e.read_payload() is None,
{}

impl<E> Diagnostic<E> {
    pub(crate) open spec fn classification(&self) -> Category<E::Rest> where E:IoDiagnostic {
        if let Some(e)=self.original() { e.category() }
        else if let Self::Load(FileError {source:LoadError::Read(read),..}) = self { read.classification() }
        else if self matches Self::Grammar((_,GrammarError::Depth | GrammarError::InvalidGroup)) {
            Category::Other
        } else { Category::InvalidData }
    }

    pub(crate) fn path(&self) -> (p:Option<&[u8]>)
        ensures self.filename()==match p { Some(path)=>Some(path@), None=>None },
    { include!(concat!(env!("RUST_RESPONSE_WALKER"),"/issue-path.rs")) }

    pub(crate) fn source(&self) -> (e:Option<&E>)
        ensures e==self.original(),
    { include!(concat!(env!("RUST_RESPONSE_WALKER"),"/issue-source.rs")) }

    pub(crate) fn kind(&self) -> (k:Category<E::Rest>) where E:IoDiagnostic,
        ensures k==self.classification(),
    { include!(concat!(env!("RUST_RESPONSE_WALKER"),"/issue-kind.rs")) }

    pub(crate) fn into_io_error(self) -> (r:E) where E:IoDiagnostic,
        ensures r.category()==self.classification(), r.raw_errno() is None,
            r.payload()==Some(self), r.read_payload() is None,
    { include!(concat!(env!("RUST_RESPONSE_WALKER"),"/issue-into_io_error.rs")) }
}

type Bytes = Seq<u8>;
pub(crate) type Call<E,F> = Option<(E, Bytes, Result<(),F>)>;

// The number uses standard unsigned Display. The underlying I/O error can
// run arbitrary user code, so its actual entry point and reply matter.
pub(crate) trait Formatter<E,U:quote::Unicode>: quote::Writer<U> {
    spec fn decimal(i:usize) -> Bytes;
    fn index(&mut self, i:usize) -> (r:Result<(),Self::Error>)
        requires old(self).failure() is None,
        ensures observed(old(self).accepted(),final(self).accepted(),final(self).failure(),Self::decimal(i),r);
    fn error(&mut self, error:&E, call:&mut Ghost<Call<E,Self::Error>>) -> (r:Result<(),Self::Error>)
        requires old(self).failure() is None, old(call)@ is None,
        ensures final(call)@ == Some((*error,old(self).accepted(),r)),
            old(self).accepted().is_prefix_of(final(self).accepted()),
            final(self).failure()==r.err();
}

broadcast proof fn append(a:Bytes,b:Bytes,c:Bytes)
    ensures #[trigger] ((a+b)+c)==a+(b+c),
{
    assert((a+b)+c =~= a+(b+c));
}


fn header<U:quote::Unicode,W:quote::Writer<U>>(f:&mut W, codec:&U, left:&[u8], path:&[u8], right:&[u8])
    -> (r:Result<(),W::Error>)
    requires old(f).failure() is None,
    ensures observed(old(f).accepted(),final(f).accepted(),final(f).failure(),
        left@+quote::spelling::<U>(path@)+right@,r),
{
    broadcast use append;
    f.bytes(left)?;
    quote::quoted_path(f,codec,path)?;
    f.bytes(right)
}

impl<E> Diagnostic<E> {
    spec fn header<U:quote::Unicode>(&self) -> Bytes {
        match self.filename() {
            None => Seq::empty(),
            Some(path) => b"response file "@ + quote::spelling::<U>(path) + b": "@,
        }
    }

    spec fn reason<U:quote::Unicode,W:Formatter<E,U>>(&self) -> Bytes {
        match *self {
            Self::Grammar((_, GrammarError::Nul)) => b"replacement argument contains a NUL byte"@,
            Self::Grammar((_, GrammarError::Depth)) => b"options files are nested too deeply"@,
            Self::Grammar((_, GrammarError::InvalidGroup)) => b"invalid response-file argument group"@,
            Self::Grammar((_, GrammarError::InvalidSpan)) => b"invalid response-file field span"@,
            Self::Grammar((_, GrammarError::InvalidPath | GrammarError::InvalidRebase)) =>
                b"cannot preserve the path of a response file"@,
            Self::Stage(FileError {source:StageError::Word(i),..}) =>
                b"cannot represent the rewritten argument at index "@ + W::decimal(i),
            Self::Load(FileError {source:LoadError::Read(read),..}) => read.reason(),
            _ => Seq::empty(),
        }
    }

    fn fmt<U:quote::Unicode,W:Formatter<E,U>>(&self, f:&mut W, codec:&U, call:&mut Ghost<Call<E,W::Error>>)
        -> (r:Result<(),W::Error>)
        requires old(f).failure() is None, old(call)@ is None,
        ensures ({
            let start=old(f).accepted();
            let end=final(f).accepted();
            let title=self.header::<U>();
            let failed=final(f).failure();
            match (self.original(),final(call)@) {
                (Some(e),Some((source,at,reply))) => source==*e && at==start+title
                    && at.is_prefix_of(end) && reply==r && failed==r.err(),
                (Some(_),None) => self.filename() is Some && r is Err && observed(start,end,failed,title,r),
                (None,None) => observed(start,end,failed,title+self.reason::<U,W>(),r),
                _ => false,
            }
        }),
    {
        broadcast use append;
        include!(concat!(env!("RUST_RESPONSE_WALKER"),"/issue-fmt.rs"))
    }
}

impl<E> ReadError<E> {
    pub(crate) open spec fn reason(&self) -> Bytes {
        match self {
            Self::Io(..) => Seq::empty(),
            Self::PathNotRegular => b"input path is not a regular file"@,
            Self::OpenedNotRegular => b"opened input is not a regular file"@,
            Self::TooLarge {..} => b"input exceeds the inspection size limit"@,
            Self::LengthMismatch {..} => b"input length differs from its contents"@,
        }
    }

    pub(crate) fn source(&self) -> (r:Option<&E>)
        ensures r==self.original(),
    { include!(concat!(env!("RUST_RESPONSE_STAGE"),"/read-source.rs")) }

    pub(crate) fn fmt<U:quote::Unicode,W:Formatter<E,U>>(
        &self,f:&mut W,call:&mut Ghost<Call<E,W::Error>>,
    ) -> (r:Result<(),W::Error>)
        requires old(f).failure() is None, old(call)@ is None,
        ensures match self.original() {
            Some(e) => final(call)@==Some((*e,old(f).accepted(),r))
                && old(f).accepted().is_prefix_of(final(f).accepted()) && final(f).failure()==r.err(),
            None => final(call)@ is None && observed(
                old(f).accepted(),final(f).accepted(),final(f).failure(),self.reason(),r),
        },
    { include!(concat!(env!("RUST_RESPONSE_STAGE"),"/read-fmt.rs")) }

    pub(crate) open spec fn classification(&self) -> Category<E::Rest> where E:IoDiagnostic {
        if let Some(e)=self.original() { e.category() }
        else if self is TooLarge { Category::FileTooLarge }
        else if self is LengthMismatch { Category::InvalidData }
        else { Category::Other }
    }

    pub(crate) fn kind(&self) -> (k:Category<E::Rest>) where E:IoDiagnostic,
        ensures k==self.classification(),
    { include!(concat!(env!("RUST_RESPONSE_STAGE"),"/read-kind.rs")) }

    pub(crate) fn into_io_error(self) -> (r:E) where E:IoDiagnostic,
        ensures r.category()==self.classification(),
            match self {
                Self::Io(_,e) => r==e,
                _ => r.read_payload()==Some(self) && r.payload() is None && r.raw_errno() is None,
            },
    { include!(concat!(env!("RUST_RESPONSE_STAGE"),"/read-into_io_error.rs")) }
}

impl<E> StoreError<E> {
    fn source(&self) -> (e:Option<&E>)
        ensures e==Some(&self.source),
    { include!(concat!(env!("RUST_RESPONSE_STAGE"),"/store-source.rs")) }

    fn fmt<U:quote::Unicode,W:Formatter<E,U>>(&self, f:&mut W, call:&mut Ghost<Call<E,W::Error>>)
        -> (r:Result<(),W::Error>)
        requires old(f).failure() is None, old(call)@ is None,
        ensures final(call)@==Some((self.source,old(f).accepted(),r))
            && old(f).accepted().is_prefix_of(final(f).accepted()) && final(f).failure()==r.err(),
    { include!(concat!(env!("RUST_RESPONSE_STAGE"),"/store-fmt.rs")) }
}

impl<E> RewriteError<E> {
    fn source(&self) -> (e:Option<&E>)
        ensures e==self.original(),
    { include!(concat!(env!("RUST_RESPONSE_STAGE"),"/rewrite-source.rs")) }

    fn into_io_error(self) -> (r:E) where E:IoDiagnostic,
        ensures match self.original() {
            Some(e) => r==*e,
            None => self matches Self::Read(read)
                && r.category()==read.classification() && r.raw_errno() is None
                && r.read_payload()==Some(read) && r.payload() is None,
        },
    { include!(concat!(env!("RUST_RESPONSE_STAGE"),"/rewrite-into_io_error.rs")) }

    fn fmt<U:quote::Unicode,W:Formatter<E,U>>(&self, f:&mut W, call:&mut Ghost<Call<E,W::Error>>)
        -> (r:Result<(),W::Error>)
        requires old(f).failure() is None, old(call)@ is None,
        ensures match self.original() {
            Some(e) => final(call)@==Some((*e,old(f).accepted(),r))
                && old(f).accepted().is_prefix_of(final(f).accepted()) && final(f).failure()==r.err(),
            None => final(call)@ is None && (self matches Self::Read(read)
                && observed(old(f).accepted(),final(f).accepted(),final(f).failure(),read.reason(),r)),
        },
    { include!(concat!(env!("RUST_RESPONSE_STAGE"),"/rewrite-fmt.rs")) }
}
}
