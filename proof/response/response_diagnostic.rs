//! Public observations of a response error, including a failed formatter.
use crate::inputs::RewriteError;
use crate::issue::{Cause, GrammarError, INDEX_PREFIX, PATH_PREFIX, PATH_SUFFIX, Reason};
use crate::load::{FileError, LoadError};
use crate::quoted_path::{self as quote, observed};
use crate::read_budget::ReadError;
use crate::staged::{StageError, StoreError};
use crate::std_wait::io_errno;
use std::io::{self, ErrorKind};
use vstd::prelude::*;
use vstd::string::StringSliceAdditionalSpecFns;

verus! {
broadcast use vstd::seq_lib::group_seq_properties;

#[verus::trusted]
#[verifier::external_type_specification]
pub struct ExErrorKind(ErrorKind);

#[verus::trusted]
pub type Category = ErrorKind;

// Observe only the outer payload. A message records whether get_ref()
// sees a boxed StringError. Other leaves unrelated payloads opaque.
#[verus::trusted]
pub enum Details {
    Response(Cause),
    Read(ReadError),
    Message(bool, Seq<u8>),
    Other,
}

#[verus::trusted]
pub uninterp spec fn category(error:&io::Error) -> Category;
#[verus::trusted]
pub uninterp spec fn details(error:&io::Error) -> Details;
#[verus::trusted]
pub assume_specification[io::Error::kind](error:&io::Error) -> (k:Category)
    ensures k == category(error);

// An OS code identifies the OS representation. Only inspect details
// on other errors, including std's inline messages and typed wrappers.
#[verus::trusted(spec)]
pub open spec fn carries(e:io::Error,kind:Category,payload:Details) -> bool {
    io_errno(&e) is None && category(&e)==kind && details(&e)==payload
}

#[verus::trusted(spec)]
pub(crate) open spec fn literal(e:io::Error,kind:Category,boxed:bool,text:Seq<u8>) -> bool {
    carries(e,kind,Details::Message(boxed,text))
}

#[verus::trusted(spec)]
pub(crate) open spec fn simple_message(e:&io::Error) -> Option<(Category,Seq<u8>)> {
    match (io_errno(e),details(e)) {
        (None,Details::Message(false,text)) => Some((category(e),text)),
        _ => None,
    }
}

impl Cause {
    pub open(crate) spec fn classification(&self) -> Category {
        if let Some(e)=self.original() { category(e) }
        else if let Self::Load(FileError {source:LoadError::Read(read),..}) = self { read.classification() }
        else if self matches Self::Grammar((_,GrammarError::Depth | GrammarError::InvalidGroup)) {
            Category::Other
        } else { Category::InvalidData }
    }

    pub(crate) fn source(&self) -> (e:Option<&io::Error>)
        ensures e==self.original(),
    { self.io_error() }
}

type Bytes = Seq<u8>;
pub(crate) type Call<F> = Option<(io::Error, Bytes, Result<(),F>)>;

// The number uses standard unsigned Display. The underlying I/O error can
// run arbitrary user code, so its actual entry point and reply matter.
pub(crate) trait Formatter<U:quote::Unicode>: quote::Writer<U> {
    spec fn decimal(i:usize) -> Bytes;
    fn index(&mut self, i:usize) -> (r:Result<(),Self::Error>)
        requires old(self).failure() is None,
        ensures observed(old(self).accepted(),final(self).accepted(),final(self).failure(),Self::decimal(i),r);
    fn error(&mut self, error:&io::Error, call:&mut Ghost<Call<Self::Error>>) -> (r:Result<(),Self::Error>)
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

impl Cause {
    spec fn header<U:quote::Unicode>(&self) -> Bytes {
        match self.filename() {
            None => Seq::empty(),
            Some(path) => PATH_PREFIX.spec_bytes() + quote::spelling::<U>(path) + PATH_SUFFIX.spec_bytes(),
        }
    }

    spec fn rendered_reason<U:quote::Unicode,W:Formatter<U>>(&self) -> Bytes {
        match self.reported_reason() {
            Reason::Message(text) | Reason::Limit(text) => text.spec_bytes(),
            Reason::Index(i) => INDEX_PREFIX.spec_bytes() + W::decimal(i),
            Reason::Read(read) => read.reason(),
            Reason::Io(_) => Seq::empty(),
        }
    }

    fn render<U:quote::Unicode,W:Formatter<U>>(&self, f:&mut W, codec:&U, call:&mut Ghost<Call<W::Error>>)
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
                (None,None) => observed(start,end,failed,title+self.rendered_reason::<U,W>(),r),
                _ => false,
            }
        }),
    {
        broadcast use append;
        if let Some(path) = self.path_bytes() {
            header(f, codec, PATH_PREFIX.as_bytes(), path, PATH_SUFFIX.as_bytes())?;
        }
        match self.reason() {
            Reason::Message(text) | Reason::Limit(text) => f.bytes(text.as_bytes()),
            Reason::Index(i) => { f.bytes(INDEX_PREFIX.as_bytes())?; f.index(i) },
            Reason::Read(read) => read.render::<U,W>(f,call),
            Reason::Io(error) => f.error(error, call),
        }
    }
}

impl ReadError {
    pub(crate) open spec fn reason(&self) -> Bytes {
        match self {
            Self::Io(..) => Seq::empty(),
            Self::PathNotRegular => b"input path is not a regular file"@,
            Self::OpenedNotRegular => b"opened input is not a regular file"@,
            Self::TooLarge {..} => b"input exceeds the inspection size limit"@,
            Self::LengthMismatch {..} => b"input length differs from its contents"@,
        }
    }

    pub(crate) fn source(&self) -> (r:Option<&io::Error>)
        ensures r==self.original(),
    { self.io_error() }

    pub(crate) fn render<U:quote::Unicode,W:Formatter<U>>(
        &self,f:&mut W,call:&mut Ghost<Call<W::Error>>,
    ) -> (r:Result<(),W::Error>)
        requires old(f).failure() is None, old(call)@ is None,
        ensures match self.original() {
            Some(e) => final(call)@==Some((*e,old(f).accepted(),r))
                && old(f).accepted().is_prefix_of(final(f).accepted()) && final(f).failure()==r.err(),
            None => final(call)@ is None && observed(
                old(f).accepted(),final(f).accepted(),final(f).failure(),self.reason(),r),
        },
    { match self {
            Self::Io(_,e) => f.error(e,call),
            Self::PathNotRegular => f.bytes(b"input path is not a regular file"),
            Self::OpenedNotRegular => f.bytes(b"opened input is not a regular file"),
            Self::TooLarge {..} => f.bytes(b"input exceeds the inspection size limit"),
            Self::LengthMismatch {..} => f.bytes(b"input length differs from its contents"),
        } }

    pub open(crate) spec fn classification(&self) -> Category {
        if let Some(e)=self.original() { category(e) }
        else if self is TooLarge { Category::FileTooLarge }
        else if self is LengthMismatch { Category::InvalidData }
        else { Category::Other }
    }
}

impl StoreError {
    fn source(&self) -> (e:Option<&io::Error>)
        ensures e==Some(&self.source),
    { Some(&self.source) }

    fn render<U:quote::Unicode,W:Formatter<U>>(&self, f:&mut W, call:&mut Ghost<Call<W::Error>>)
        -> (r:Result<(),W::Error>)
        requires old(f).failure() is None, old(call)@ is None,
        ensures final(call)@==Some((self.source,old(f).accepted(),r))
            && old(f).accepted().is_prefix_of(final(f).accepted()) && final(f).failure()==r.err(),
    { f.error(&self.source,call) }
}

impl RewriteError {
    fn source(&self) -> (e:Option<&io::Error>)
        ensures e==self.original(),
    { self.io_error() }

    fn render<U:quote::Unicode,W:Formatter<U>>(&self, f:&mut W, call:&mut Ghost<Call<W::Error>>)
        -> (r:Result<(),W::Error>)
        requires old(f).failure() is None, old(call)@ is None,
        ensures match self.original() {
            Some(e) => final(call)@==Some((*e,old(f).accepted(),r))
                && old(f).accepted().is_prefix_of(final(f).accepted()) && final(f).failure()==r.err(),
            None => final(call)@ is None && (self matches Self::Read(read)
                && observed(old(f).accepted(),final(f).accepted(),final(f).failure(),read.reason(),r)),
        },
    { match self {
            Self::Read(read) => read.render::<U,W>(f,call),
            Self::Edit(e) | Self::Store(StoreError {source:e,..}) => f.error(e,call),
        } }
}
}
