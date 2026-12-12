//! Public observations of a response error, including a failed formatter.
use crate::issue::GrammarError;
use crate::load::{FileError, LoadError};
use crate::quoted_path::{self as quote, observed};
use crate::staged::StageError;
use vstd::prelude::*;

verus! {
broadcast use vstd::seq_lib::group_seq_properties;

// Unix OsStr and Path views preserve the borrowed bytes. Upcasting to
// dyn Error preserves the borrowed cause.
fn borrowed<T:?Sized>(v:&T) -> (r:&T) ensures r==v, { v }

// Keep all undeclared standard kinds distinct through the opaque K.
enum Category<K> { Other, InvalidData, Remaining(K) }
type Diagnostic<E> = crate::issue::Cause<E,E,E,E>;

trait IoDiagnostic: Sized {
    type Rest;
    spec fn category(&self) -> Category<Self::Rest>;
    spec fn payload(&self) -> Option<Diagnostic<Self>>;

    fn kind(&self) -> (k:Category<Self::Rest>) ensures k==self.category();
    fn new(k:Category<Self::Rest>,error:Diagnostic<Self>) -> (r:Self)
        ensures r.category()==k, r.payload()==Some(error);
}

impl<E> Diagnostic<E> {
    spec fn classification(&self) -> Category<E::Rest> where E:IoDiagnostic {
        if let Some(e)=self.original() { e.category() }
        else if self matches Self::Grammar((_,GrammarError::Depth | GrammarError::InvalidGroup)) {
            Category::Other
        } else { Category::InvalidData }
    }

    fn path(&self) -> (p:Option<&[u8]>)
        ensures self.filename()==match p { Some(path)=>Some(path@), None=>None },
    { include!(concat!(env!("RUST_RESPONSE_WALKER"),"/issue-path.rs")) }

    fn source(&self) -> (e:Option<&E>)
        ensures e==self.original(),
    { include!(concat!(env!("RUST_RESPONSE_WALKER"),"/issue-source.rs")) }

    fn kind(&self) -> (k:Category<E::Rest>) where E:IoDiagnostic,
        ensures k==self.classification(),
    { include!(concat!(env!("RUST_RESPONSE_WALKER"),"/issue-kind.rs")) }

    fn into_io_error(self) -> (r:E) where E:IoDiagnostic,
        ensures r.category()==self.classification(), r.payload()==Some(self),
    { include!(concat!(env!("RUST_RESPONSE_WALKER"),"/issue-into_io_error.rs")) }
}

type Bytes = Seq<u8>;
type Call<E,F> = Option<(E, Bytes, Result<(),F>)>;

// The number uses standard unsigned Display. The underlying I/O error can
// run arbitrary user code, so its actual entry point and reply matter.
trait Formatter<E,U:quote::Unicode>: quote::Writer<U> {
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

fn header<U:quote::Unicode,W:quote::Writer<U>>(f:&mut W, codec:&U, left:&[u8], path:&[u8], right:&[u8])
    -> (r:Result<(),W::Error>)
    requires old(f).failure() is None,
    ensures observed(old(f).accepted(),final(f).accepted(),final(f).failure(),
        left@+quote::spelling::<U>(path@)+right@,r),
{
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
        proof {
            assert forall|a:Bytes,b:Bytes,c:Bytes| #[trigger] ((a+b)+c) == a+(b+c) by {
                assert((a+b)+c =~= a+(b+c));
            }
        }
        include!(concat!(env!("RUST_RESPONSE_WALKER"),"/issue-fmt.rs"))
    }
}
}
