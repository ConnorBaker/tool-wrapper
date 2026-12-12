//! Caller-visible byte rewrites of generated files and their error projections.
use crate::{
    direct::{self, DirectCleanup, DirectEditCause, RejectedEntry},
    file_identity::Version,
};
use vstd::prelude::*;

verus! {
    pub(super) trait Fault:Sized {
        spec fn input(message:Seq<char>)->Self;
        spec fn other_message(message:Seq<char>)->Self;
        fn invalid(message:&str)->(e:Self) ensures e==Self::input(message@);
        fn other(message:&str)->(e:Self) ensures e==Self::other_message(message@);
    }

    pub(super) struct GeneratedFile<P>{pub(super) path:P,pub(super) before:Option<Version>}
    pub(crate) struct DirectEditError<P,E> {
        pub(crate) path: P,
        pub(crate) cause: DirectEditCause<E>,
    }
    pub(crate) open spec fn public_result<P,E,O>(p:P,raw:Result<O,DirectEditCause<E>>,out:Result<O,DirectEditError<P,E>>)->bool {
        match (raw,out) {
            (Ok(value),Ok(observed))=>value==observed,(Err(c),Err(e))=>e.path==p && e.cause==c,_=>false,
        }
    }
    pub(crate) open spec fn inner<P,E,O>(out:Result<O,DirectEditError<P,E>>)->Result<O,DirectEditCause<E>> {
        match out {Ok(value)=>Ok(value),Err(e)=>Err(e.cause)}
    }
    impl<P> GeneratedFile<P> {
        pub(super) fn edit<H,C,E,I:direct::Output<P,H,C,E>>(self,io:&mut I,update:C)->(r:Result<(),DirectEditError<P,E>>)
            requires old(io).active(),
            ensures final(io).active(), final(io).scope()==old(io).scope(),
                final(io).events().take(old(io).events().len() as int)==old(io).events(),
                public_result(self.path,inner(r),r) &&
                    direct::finished(final(io).events().skip(old(io).events().len() as int),self.path,self.before,update,inner(r)),
        {include!(concat!(env!("PUBLIC_VALUES"),"/generated_edit.rs"))}
    }

    enum Fragment<P,E> { Path(Seq<char>,P), Words(Seq<char>), WithError(Seq<char>,E) }
    spec fn text<P,E>(cause:DirectEditCause<E>)->(Fragment<P,E>,Option<Fragment<P,E>>) {
        use direct::DirectEditCause::*;
        use Fragment::*;
        match cause {
            BeforeEdit(e)=>(WithError("cannot prepare direct output: {e}"@,e),None),
            Rejected(RejectedEntry::Nonregular)=>(Words("output is not a regular file"@),None),
            Rejected(RejectedEntry::MultipleLinks)=>(Words("output must have one link"@),None),
            MissingOrUnchanged=>(Words("producer output is absent or unchanged"@),None),
            ChangedBeforeOpen=>(Words("output changed before it could be opened"@),None),
            CloseFailed(e)=>(WithError("output close failed ({e})"@,e),None),
            EditFailed{error,cleanup}=>(WithError("output edit failed ({error}), "@,error),Some(match cleanup {
                DirectCleanup::Absent=>Words("output path was absent"@),
                DirectCleanup::Skipped=>Words("cleanup skipped a different or unsuitable entry"@),
                DirectCleanup::Unlinked=>Words("output path was unlinked"@),
                DirectCleanup::LookupFailed(e)=>WithError("cleanup lookup failed: {e}"@,e),
                DirectCleanup::UnlinkFailed(e)=>WithError("cleanup unlink failed: {e}"@,e),
            })),
        }
    }
    trait Formatter<P,E> {
        spec fn fragments(&self)->Seq<(Fragment<P,E>,Result<(),u8>)>;
        fn path(&mut self,t:&str,p:&P)->(r:Result<(),u8>)
            ensures final(self).fragments()==old(self).fragments().push((Fragment::Path(t@,*p),r));
        fn write_str(&mut self,t:&str)->(r:Result<(),u8>)
            ensures final(self).fragments()==old(self).fragments().push((Fragment::Words(t@),r));
        fn with_error(&mut self,t:&str,e:&E)->(r:Result<(),u8>)
            ensures final(self).fragments()==old(self).fragments().push((Fragment::WithError(t@,*e),r));
    }
    spec fn printed<P,E>(before:Seq<(Fragment<P,E>,Result<(),u8>)>,after:Seq<(Fragment<P,E>,Result<(),u8>)>,path:P,cause:DirectEditCause<E>,r:Result<(),u8>)->bool {
        let first=after[before.len() as int];
        let second=after[before.len() as int+1];
        let (description,detail)=text::<P,E>(cause);
        &&& first.0==Fragment::Path("{}: "@,path)
        &&& if first.1 is Err {after==before.push(first) && r==first.1}
            else {second.0==description && if second.1 is Err || detail is None {after==before.push(first).push(second) && r==second.1}
                  else {after==before.push(first).push(second).push((detail.unwrap(),r))}}
    }
    impl<P,E> DirectEditError<P,E> {
        fn source(&self)->(r:Option<&E>) ensures match self.cause {
            DirectEditCause::BeforeEdit(e)|DirectEditCause::CloseFailed(e)|DirectEditCause::EditFailed{error:e,..}=>r matches Some(x) && *x==e,
            _=>r is None,
        },
        {include!(concat!(env!("PUBLIC_VALUES"),"/generated_source.rs"))}
        fn fmt<F:Formatter<P,E>>(&self,f:&mut F)->(r:Result<(),u8>)
            ensures printed(old(f).fragments(),final(f).fragments(),self.path,self.cause,r),
        {include!(concat!(env!("PUBLIC_VALUES"),"/generated_fmt.rs"))}
    }
}

use crate::artifact_admission as admission;

verus! {
    pub(super) closed spec fn reason<E:Fault>(e:admission::Rejection<E>)->E {
        match e {
            admission::Rejection::Io(e)=>e,
            admission::Rejection::NotRegular=>E::input("artifact requires a regular file"@),
            admission::Rejection::Append=>E::input("positioned artifact edits require append mode to be disabled"@),
            admission::Rejection::ChangedLength=>E::other_message("the artifact length changed before editing"@),
        }
    }
    pub(super) fn admission_error<E:Fault>(error:admission::Rejection<E>)->(r:E) ensures r==reason(error),
    {include!(concat!(env!("PUBLIC_VALUES"),"/generated_error.rs"))}
}

// Generated byte rewrites use the same native error vocabulary as Artifact.
#[cfg(pinned_elf)]
mod native {
    use super::*;
    use crate::native_artifact::Error;

    verus! {
        impl Fault for Error {
            closed spec fn input(message:Seq<char>)->Self {
                if message == "artifact requires a regular file"@ {Self::NotRegular} else {Self::Append}
            }
            closed spec fn other_message(_message:Seq<char>)->Self { Self::ChangedLength }
            fn invalid(message:&str)->Self {
                if message == "artifact requires a regular file" {Self::NotRegular} else {Self::Append}
            }
            fn other(_message:&str)->Self { Self::ChangedLength }
        }
    }
}
