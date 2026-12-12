//! Caller-visible byte rewrites of generated files and their error projections.
use crate::{
    direct::{self, DirectCleanup, DirectEditCause, RejectedEntry},
    file_identity::{Entry, Version},
    rewrite::{self, Backing, Editor, Operation},
};
use vstd::prelude::*;

verus! {
    type Decision<E>=Result<Option<Vec<u8>>,E>;
    type Actual<E>=Option<(Seq<u8>,Decision<E>)>;
    trait Fault:Sized {
        spec fn input(message:Seq<char>)->Self;
        spec fn other_message(message:Seq<char>)->Self;
        fn invalid(message:&str)->(e:Self) ensures e==Self::input(message@);
        fn other(message:&str)->(e:Self) ensures e==Self::other_message(message@);
        spec fn wrong_size()->Self;
        fn wrong_length()->(e:Self) ensures e==Self::wrong_size();
    }
    // A witness for the shared file-rewrite contract, constructed from the
    // callback's observed result. File rewrites never use wrong_length.
    struct Observed<E>(Decision<E>);
    impl<E:Fault> Editor for Observed<E> {
        type Error=E;
        closed spec fn decision(&self,_bytes:Seq<u8>)->Decision<E> {self.0}
        closed spec fn length_error()->E {E::wrong_size()}
        fn edit(self,_bytes:&[u8])->Decision<E> {self.0}
        fn wrong_length()->E {E::wrong_length()}
    }
    #[verifier::prophetic]
    spec fn callable<C:FnOnce(&[u8])->Decision<E>,E>(c:C)->bool {
        forall|s:&[u8]| #[trigger] c.requires((s,))
    }
    #[verifier::prophetic]
    spec fn returned<C:FnOnce(&[u8])->Decision<E>,E>(c:C,input:Seq<u8>,r:Decision<E>)->bool {
        exists|s:&[u8]| s@==input && #[trigger] c.ensures((s,),r)
    }
    fn call<C:FnOnce(&[u8])->Decision<E>,E>(edit:C,snapshot:&[u8],actual:&mut Ghost<Actual<E>>)->(r:Decision<E>)
        requires callable(edit),
        ensures final(actual)@==Some((snapshot@,r)),returned(edit,snapshot@,r),
    {
        let r=edit(snapshot); proof { *actual=Ghost(Some((snapshot@,r))); } r
    }
    #[verifier::prophetic]
    spec fn byte_result<C:FnOnce(&[u8])->Decision<E>,E:Fault>(c:C,actual:Actual<E>,initial:u64,size:u64,before:Seq<u8>,after:Seq<u8>,
        buffered:bool,steps:Seq<Operation<E>>,r:Result<(),E>)->bool {
        let decision=match actual {Some((_,r))=>r,None=>Ok(None)};
        &&& rewrite::finished(Observed(decision),initial,size,before,after,buffered,steps,r)
        &&& match steps[0] {
            Operation::Read(n,Ok(()))=>actual matches Some((input,answer)) && input==before.take(n as int) && returned(c,input,answer),
            _=>actual is None,
        }
    }
    fn file_bytes<B:Backing<Error=E>,C:FnOnce(&[u8])->Decision<E>,E:Fault>(io:&mut B,size:&mut u64,edit:C,actual:&mut Ghost<Actual<E>>)
        ->(r:Result<(),E>)
        requires old(io).ready(),*old(size)<=old(io).image().len(),old(io).operations().len()==0,old(actual)@ is None,callable(edit),
        ensures old(io).witnessed(final(io)),final(io).descriptor()==old(io).descriptor(),final(io).ready(),byte_result(edit,final(actual)@,*old(size),*final(size),old(io).image(),final(io).image(),old(io).buffered(),final(io).operations(),r),
    {include!(concat!(env!("PUBLIC_VALUES"),"/generated_file.rs"))}

    trait Mode<E> {
        spec fn inspected(&self)->(u32,Result<bool,E>);
        fn appends(&mut self,fd:u32)->(r:Result<bool,E>) ensures final(self).inspected()==(fd,r);
    }
    spec fn permitted<E:Fault>(answer:Result<bool,E>)->Result<(),E> {
        match answer {Ok(false)=>Ok(()),Ok(true)=>Err(reason(admission::Rejection::Append)),Err(e)=>Err(e)}
    }
    fn positioned<E:Fault,M:Mode<E>>(mode:&mut M,fd:u32)->(r:Result<(),E>)
        ensures final(mode).inspected().0==fd,r==permitted(final(mode).inspected().1),
    {include!(concat!(env!("PUBLIC_VALUES"),"/generated_positioned.rs"))}
    fn bytes<B:Backing<Error=E>,M:Mode<E>,C:FnOnce(&[u8])->Decision<E>,E:Fault>(
        mode:&mut M,fd:u32,io:&mut B,size:&mut u64,edit:C,actual:&mut Ghost<Actual<E>>)->(r:Result<(),E>)
        requires old(io).ready(),*old(size)<=old(io).image().len(),old(io).operations().len()==0,old(actual)@ is None,callable(edit),
        ensures final(io).descriptor()==old(io).descriptor(),final(io).ready(), final(mode).inspected().0==fd,match permitted(final(mode).inspected().1) {
            Err(e)=>r==Err(e) && *final(io)==*old(io) && *final(size)==*old(size) && final(actual)@ is None,
            Ok(())=>old(io).witnessed(final(io)) && byte_result(edit,final(actual)@,*old(size),*final(size),old(io).image(),final(io).image(),old(io).buffered(),final(io).operations(),r),
        },
    {include!(concat!(env!("PUBLIC_VALUES"),"/generated_bytes.rs"))}
}

verus! {
    struct GeneratedFile<P>{path:P,before:Option<Version>}
    pub(crate) struct DirectEditError<P,E> {
        pub(crate) path: P,
        pub(crate) cause: DirectEditCause<E>,
    }
    #[verifier::reject_recursive_types(E)]
    struct Text<C:FnOnce(&[u8])->Decision<E>,E>(C);
    impl<C:FnOnce(&[u8])->Decision<E>,E> Text<C,E> {
        #[verifier::prophetic]
        #[verifier::type_invariant]
        spec fn total(&self)->bool {callable(self.0)}
    }

    trait Lookup<P,E> {
        spec fn sample(&self)->(P,Result<Option<Entry>,E>);
        fn lookup(&mut self,path:&P)->(r:Result<Option<Entry>,E>) ensures final(self).sample()==(*path,r);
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
        fn new<E,I:Lookup<P,E>>(path:P,io:&mut I)->(r:Result<Self,DirectEditError<P,E>>)
            ensures final(io).sample().0==path,match (r,direct::initial(final(io).sample().1)) {
                (Ok(v),Ok(before))=>v.path==path && v.before==before,(Err(e),Err(cause))=>e.path==path && e.cause==cause,_=>false,
            },
        {include!(concat!(env!("PUBLIC_VALUES"),"/generated_new.rs"))}
        fn edit<H,C,E,I:direct::Output<P,H,C,E>>(self,io:&mut I,update:C)->(r:Result<(),DirectEditError<P,E>>)
            requires old(io).active(),
            ensures final(io).events().take(old(io).events().len() as int)==old(io).events(),
                public_result(self.path,inner(r),r) &&
                    direct::finished(final(io).events().skip(old(io).events().len() as int),self.path,self.before,update,inner(r)),
        {include!(concat!(env!("PUBLIC_VALUES"),"/generated_edit.rs"))}
        fn rewrite_text<H,C:FnOnce(&[u8])->Decision<E>,E,I:direct::Output<P,H,Text<C,E>,E>>(self,io:&mut I,rewrite:C)->(r:Result<(),DirectEditError<P,E>>)
            requires callable(rewrite), old(io).active(),
            ensures final(io).events().take(old(io).events().len() as int)==old(io).events(),
                public_result(self.path,inner(r),r) &&
                    direct::finished(final(io).events().skip(old(io).events().len() as int),self.path,self.before,Text(rewrite),inner(r)),
        {include!(concat!(env!("PUBLIC_VALUES"),"/generated_rewrite.rs"))}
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
    // The namespace adapter supplies the same primitives checked by the
    // native direct lookup/open/close/unlink harnesses. A fresh borrowed view
    // refers to the admitted descriptor and its sampled, stable length.
    trait Runtime<P,E:Fault> {
        type Inspection:admission::Inspection<u32,E>;
        type File:Backing<Error=E>;
        type Mode:Mode<E>;
        fn inspection(&mut self,fd:u32)->Self::Inspection;
        fn borrow(&mut self,fd:u32,size:u64)->(r:(Self::File,Self::Mode))
            ensures r.0.ready(),r.0.operations().len()==0,r.0.image().len()==size,
                r.0.descriptor() matches Some((slot,_,_,_)) && slot==fd;
        fn lookup(&mut self,path:&P)->Result<Option<Entry>,E>;
        fn open(&mut self,path:&P)->Result<(u32,Entry),E>;
        fn close(&mut self,fd:u32)->direct::Close<E>;
        fn unlink(&mut self,path:&P,fd:&u32)->Result<(),E>;
    }
    struct Mutation<E> {
        mode:Result<bool,E>,before:Seq<u8>,after:Seq<u8>,size:u64,buffered:bool,
        actual:Actual<E>,steps:Seq<Operation<E>>,descriptor:Option<(u32,int,int,bool)>,
    }
    struct Attempt<E> {
        sampled:Seq<admission::Observation<u32,E>>,admission:Result<u64,admission::Rejection<E>>,
        mutation:Option<Mutation<E>>,
    }

    fn capture_admission<P,E:Fault,I:Runtime<P,E>>(io:&mut I,file:&u32,expected:u64,record:&mut Ghost<Option<Attempt<E>>>)
        ->(r:Result<u64,admission::Rejection<E>>)
        ensures final(record)@ matches Some(w) && w.admission==r && w.mutation is None &&
            admission::admitted(w.sampled,*file,Some(expected),r) && (r matches Ok(n) ==> n==expected),
    {
        use admission::Inspection;
        let mut inspection=io.inspection(*file);
        let ghost start=inspection.events().len();
        let r=admission::admit(&mut inspection,file,Some(expected));
        proof {*record=Ghost(Some(Attempt{sampled:inspection.events().skip(start as int),admission:r,mutation:None}));}
        r
    }
    #[verifier::prophetic]
    spec fn performed<C:FnOnce(&[u8])->Decision<E>,E:Fault>(fd:u32,initial:u64,c:C,w:Mutation<E>,r:Result<(),E>)->bool {
        &&& w.descriptor matches Some((slot,_,_,_)) && slot==fd
        &&& w.before.len()==initial
        &&& match permitted(w.mode) {
            Err(e)=>r==Err(e) && w.before==w.after && w.size==initial && w.actual is None && w.steps.len()==0,
            Ok(())=>byte_result(c,w.actual,initial,w.size,w.before,w.after,w.buffered,w.steps,r),
        }
    }
    fn invoke_bytes<P,C:FnOnce(&[u8])->Decision<E>,E:Fault,I:Runtime<P,E>>(io:&mut I,file:&u32,size:u64,editor:Text<C,E>,record:&mut Ghost<Option<Attempt<E>>>)
        ->(r:Result<(),E>)
        requires old(record)@ is Some,
        ensures final(record)@ matches Some(w) && w.sampled==old(record)@.unwrap().sampled && w.admission==old(record)@.unwrap().admission &&
            (w.mutation matches Some(m) && performed(*file,size,editor.0,m,r)),
    {
        proof { use_type_invariant(&editor); }
        let (mut backing,mut mode)=io.borrow(*file,size);
        let ghost before=backing.image();
        let ghost buffered=backing.buffered();
        let mut length=size;
        let mut actual=Ghost(None);
        let r=bytes(&mut mode,*file,&mut backing,&mut length,editor.0,&mut actual);
        proof {
            let m=Mutation{mode:mode.inspected().1,before,after:backing.image(),size:length,buffered,
                actual:actual@,steps:backing.operations(),descriptor:backing.descriptor()};
            *record=Ghost(Some(Attempt{mutation:Some(m),..record@.unwrap()}));
        }
        r
    }
    #[verifier::prophetic]
    spec fn witnessed<C:FnOnce(&[u8])->Decision<E>,E:Fault>(fd:u32,size:u64,c:C,w:Attempt<E>,r:Result<Result<(),E>,admission::Rejection<E>>)->bool {
        &&& admission::admitted(w.sampled,fd,Some(size),w.admission)
        &&& match (w.admission,r) {
            (Ok(n),Ok(reply))=>n==size && (w.mutation matches Some(m) && performed(fd,size,c,m,reply)),
            (Err(e),Err(f))=>e==f && w.mutation is None,
            _=>false,
        }
    }
    fn checked<P,C:FnOnce(&[u8])->Decision<E>,E:Fault,I:Runtime<P,E>>(io:&mut I,file:&u32,expected:u64,editor:Text<C,E>,record:&mut Ghost<Option<Attempt<E>>>)
        ->(r:Result<Result<(),E>,admission::Rejection<E>>)
        ensures final(record)@ matches Some(w) && witnessed(*file,expected,editor.0,w,r),
    {include!(concat!(env!("PUBLIC_VALUES"),"/generated_checked.rs"))}
}

verus! {
    spec fn reason<E:Fault>(e:admission::Rejection<E>)->E {
        match e {
            admission::Rejection::Io(e)=>e,
            admission::Rejection::NotRegular=>E::input("artifact requires a regular file"@),
            admission::Rejection::Append=>E::input("positioned artifact edits require append mode to be disabled"@),
            admission::Rejection::ChangedLength=>E::other_message("the artifact length changed before editing"@),
        }
    }
    fn admission_error<E:Fault>(error:admission::Rejection<E>)->(r:E) ensures r==reason(error),
    {include!(concat!(env!("PUBLIC_VALUES"),"/generated_error.rs"))}
    #[verifier::prophetic]
    spec fn linked<P,C:FnOnce(&[u8])->Decision<E>,E:Fault>(event:direct::Event<P,u32,Text<C,E>,E>,record:Attempt<E>)->bool {
        match event {
            direct::Event::Edit(fd,size,text,reply)=> match record.admission {
                Ok(_)=>reply matches Ok(inner) && witnessed(fd,size,text.0,record,Ok(inner)),
                Err(e)=>reply==Err(reason(e)) && witnessed(fd,size,text.0,record,Err(e)),
            },_=>true,
        }
    }
    type Event<P,C,E>=direct::Event<P,u32,Text<C,E>,E>;
    #[verifier::reject_recursive_types(E)]
    struct Checked<P,C:FnOnce(&[u8])->Decision<E>,E:Fault,I:Runtime<P,E>> {
        io:I,log:Ghost<Seq<Event<P,C,E>>>,details:Ghost<Map<int,Attempt<E>>>,
    }
    impl<P,C:FnOnce(&[u8])->Decision<E>,E:Fault,I:Runtime<P,E>> Checked<P,C,E,I> {
        #[verifier::prophetic]
        #[verifier::type_invariant]
        spec fn recorded(&self)->bool {
            forall|i:int| 0<=i<self.log@.len() && #[trigger] self.log@[i] is Edit ==>
                self.details@.contains_key(i) && linked(self.log@[i],self.details@[i])
        }
        fn note(&mut self,Ghost(event):Ghost<Event<P,C,E>>,Ghost(record):Ghost<Option<Attempt<E>>>)
            requires (event is Edit) ==> (record matches Some(w) && linked(event,w)),
            ensures final(self).log@==old(self).log@.push(event),
        {
            proof{
                use_type_invariant(&*self);
                let prior=self.log@;
                if let Some(w)=record {self.details=Ghost(self.details@.insert(prior.len() as int,w));}
                self.log=Ghost(prior.push(event));
                assert forall|i:int| 0<=i<self.log@.len() && #[trigger] self.log@[i] is Edit implies
                    self.details@.contains_key(i) && linked(self.log@[i],self.details@[i]) by {
                    if i<prior.len(){assert(self.log@[i]==prior[i]);}
                }
            }
        }
    }
    impl<P,C:FnOnce(&[u8])->Decision<E>,E:Fault,I:Runtime<P,E>> direct::Output<P,u32,Text<C,E>,E> for Checked<P,C,E,I> {
        type Scope = ();
        closed spec fn scope(&self) -> () { () }
        open spec fn active(&self) -> bool { true }
        closed spec fn events(&self)->Seq<Event<P,C,E>>{self.log@}
        fn lookup(&mut self,path:&P)->(r:Result<Option<Entry>,E>) {
            let r=self.io.lookup(path);self.note(Ghost(direct::Event::Lookup(*path,r)),Ghost(None));r
        }
        fn open(&mut self,path:&P)->(r:Result<(u32,Entry),E>) {
            let r=self.io.open(path);self.note(Ghost(direct::Event::Open(*path,r)),Ghost(None));r
        }
        fn close(&mut self,file:u32)->(r:direct::Close<E>) {
            let r=self.io.close(file);self.note(Ghost(direct::Event::Close(file,r)),Ghost(None));r
        }
        fn unlink(&mut self,path:&P,file:&u32)->(r:Result<(),E>) {
            let r=self.io.unlink(path,file);self.note(Ghost(direct::Event::Unlink(*path,*file,r)),Ghost(None));r
        }
        fn update(&mut self,file:&u32,size:u64,editor:Text<C,E>)->(r:Result<Result<(),E>,E>) {
            let mut record=Ghost(None);
            let r=match checked(&mut self.io,file,size,editor,&mut record) {Ok(inner)=>Ok(inner),Err(cause)=>Err(admission_error(cause))};
            self.note(Ghost(direct::Event::Edit(*file,size,editor,r)),record);
            r
        }
    }

    fn standalone<P,C:FnOnce(&[u8])->Decision<E>,E:Fault,I:Runtime<P,E>>(generated:GeneratedFile<P>,io:&mut Checked<P,C,E,I>,edit:C)
        ->(r:Result<(),DirectEditError<P,E>>)
        requires callable(edit),old(io).log@.len()==0,
        ensures public_result(generated.path,inner(r),r),
            direct::finished(final(io).log@,generated.path,generated.before,Text(edit),inner(r)),
            forall|i:int| 0<=i<final(io).log@.len() && #[trigger] final(io).log@[i] is Edit ==>
                final(io).details@.contains_key(i) && linked(final(io).log@[i],final(io).details@[i]),
    {
        let r=generated.rewrite_text(io,edit);
        proof{use_type_invariant(&*io);assert(io.log@.skip(0) =~= io.log@);}
        r
    }
}

// Instantiate the file-byte law with the checked native read, truncate and
// write adapters. Failure payloads here use the native artifact vocabulary.
#[cfg(pinned_elf)]
mod native {
    use super::*;
    use crate::{
        elf_exact_read::Allocator,
        native_artifact::{self, Error},
        staged::OpenFile,
    };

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
            closed spec fn wrong_size()->Self { Self::WrongLength }
            fn wrong_length()->Self { Self::WrongLength }
        }

        // The fd and reply are decoded from the kernel's actual last call.
        struct Flags<K:native_artifact::Kernel>(K);
        impl<K:native_artifact::Kernel> Mode<Error> for Flags<K> {
            closed spec fn inspected(&self)->(u32,Result<bool,Error>) {
                match self.0.control().last() {
                    native_artifact::Control::Flags(fd,_,result)=>(fd,match result {
                        Ok(flags)=>Ok(flags & native_artifact::APPEND != 0), Err(error)=>Err(error),
                    }),
                    _=>(0,Err(Error::Append)),
                }
            }
            fn appends(&mut self,fd:u32)->Result<bool,Error> {
                native_artifact::appends_at(&mut self.0,fd)
            }
        }

        fn rewrite<K:native_artifact::Kernel,A:Allocator,C:FnOnce(&[u8])->Decision<Error>>(
            mode:&mut Flags<K>,fd:u32,io:&mut native_artifact::Backing<K,A>,size:&mut u64,
            edit:C,actual:&mut Ghost<Actual<Error>>,
        )->(r:Result<(),Error>)
            requires old(mode).0 == old(io).kernel, fd == old(io).kernel.slot(),
                Backing::ready(old(io)),*old(size)==old(io).image().len(),old(io).operations().len()==0,
                old(actual)@ is None,callable(edit),
            ensures Backing::ready(final(io)),final(io).descriptor()==old(io).descriptor(),
                final(mode).inspected().0==fd,
                match permitted(final(mode).inspected().1) {
                    Err(e)=>r==Err(e) && *final(io)==*old(io) && *final(size)==*old(size) && final(actual)@ is None,
                    Ok(())=>old(io).witnessed(final(io)) && byte_result(edit,final(actual)@,*old(size),*final(size),old(io).image(),final(io).image(),
                        old(io).buffered(),final(io).operations(),r),
                },
        { bytes(mode,fd,io,size,edit,actual) }
    }
}
