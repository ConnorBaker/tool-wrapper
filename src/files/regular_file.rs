//! The admitted owner supplies both seeks and the capped stream.

use std::{
    fs::File,
    io::{Read, Seek, SeekFrom},
};

use crate::read_budget::{ReadError, ReadOperation, observe_io};

#[cfg(verus_keep_ghost)]
use {
    super::response_take::{self, Transfer, collected, collection, terminal_read_error},
    crate::{
        installed_open::{description, slot},
        read_budget::{ReadState, read_cap, settled},
        std_wait::io_errno,
    },
    std::io::{self, Take},
    vstd::prelude::*,
};

// The second seek and the extra byte distinguish the measured length
// from the bytes actually available. Only agreement spends the budget.
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires old(collection)@ is None,
    ensures ({
        let file = Stream { initial:*old(owner), owner:*final(owner), stream:final(collection)@ };
        &&& file.on_owner(slot(old(owner)) as int)
        &&& settled(file.state(),*old(remaining),*final(remaining),
            match result { Ok(bytes) => Ok(bytes@), Err(e) => Err(e) })
    }),
))]
pub(super) fn read_bounded(
    owner: &mut File,
    remaining: &mut usize,
    #[cfg(verus_keep_ghost)] collection: &mut Ghost<Option<Collection>>,
) -> Result<Vec<u8>, ReadError> {
    let length = observe_io(ReadOperation::Measure, owner.seek(SeekFrom::End(0)))?;
    if length > *remaining as u64 {
        return Err(ReadError::TooLarge {
            measured: length,
            remaining: *remaining,
        });
    }
    observe_io(
        ReadOperation::Rewind(length),
        owner.seek(SeekFrom::Start(0)),
    )?;
    proof! { std_file_take(); }
    let mut bytes = Vec::new();
    let mut input = (&*owner).take(length.saturating_add(1));
    let result = input.read_to_end(&mut bytes);
    proof! {
        *collection = Ghost(Some((transfers(&input), match &result {
            Ok(_) => Ok(()),
            Err(e) => Err(*e),
        })));
    }
    observe_io(ReadOperation::Read(length), result)?;
    if bytes.len() as u64 != length {
        return Err(ReadError::LengthMismatch {
            measured: length,
            collected: bytes.len(),
        });
    }
    *remaining -= bytes.len();
    Ok(bytes)
}

verus! {
    broadcast use vstd::seq_lib::group_seq_properties;

    #[verus::trusted]
    #[verifier::external_type_specification]
    pub struct ExSeekFrom(SeekFrom);

    #[verus::trusted]
    type SeekCall = (i32,SeekFrom,io::Result<u64>);

    #[verus::trusted]
    pub uninterp spec fn seek_calls(file:&File) -> Seq<SeekCall>;

    #[verus::trusted]
    pub assume_specification[<File as Seek>::seek](file:&mut File,from:SeekFrom) -> (r:io::Result<u64>)
        ensures slot(final(file))==slot(old(file)), description(final(file))==description(old(file)),
            seek_calls(final(file))==seek_calls(old(file)).push((slot(old(file)),from,r)),
            r matches Err(e) ==> io_errno(&e) is Some;

    #[verus::trusted]
    #[verifier::external_type_specification]
    #[verifier::external_body]
    #[verifier::reject_recursive_types(R)]
    pub struct ExTake<R>(Take<R>);

    #[verus::trusted]
    pub uninterp spec fn take_file<R: ?Sized>() -> bool;
    #[verus::trusted]
    pub uninterp spec fn collect_file<R: ?Sized>() -> bool;
    #[verus::trusted]
    pub uninterp spec fn source_slot<R: ?Sized>(input:&R) -> i32;
    #[verus::trusted]
    pub uninterp spec fn cap<R: ?Sized>(input:&R) -> u64;
    #[verus::trusted]
    pub uninterp spec fn transfers<R: ?Sized>(input:&R) -> Seq<Transfer>;

    // Only the exact std File implementations opt into these contracts.
    #[verus::trusted]
    #[verifier::external_body]
    proof fn std_file_take()
        ensures take_file::<&File>(), collect_file::<Take<&File>>(),
            forall|file:&File| #[trigger] source_slot(&file)==slot(file),
    {}

    #[verus::trusted]
    #[verifier::external_trait_specification]
    pub trait ExRead {
        type ExternalTraitSpecificationFor: Read;

        fn take(self, limit:u64) -> (r:Take<Self>) where Self:Sized
            ensures take_file::<Self>() ==> source_slot(&r)==source_slot(&self) && cap(&r)==limit;

        fn read_to_end(&mut self,bytes:&mut Vec<u8>) -> (r:io::Result<usize>)
            ensures collect_file::<Self>() && old(bytes)@.len()==0 ==>
                collection(transfers(final(self)),source_slot(old(self)),cap(old(self)) as int,
                    match r { Ok(_) => Ok(final(bytes)@), Err(e) => Err(e) });
    }

    pub(super) type Collection = (Seq<Transfer>, io::Result<()>);

    // The two File snapshots are observations of a single owner. The
    // production code carries only that File and the collected bytes.
    pub(super) struct Stream {
        pub initial: File,
        pub owner: File,
        pub stream: Option<Collection>,
    }

    impl Stream {
        pub(super) open spec fn unread(file:File) -> Self {
            Stream { initial:file, owner:file, stream:None }
        }

        pub(super) open spec fn handle(&self) -> int { slot(&self.owner) as int }

        pub(super) open spec fn state(&self) -> ReadState {
            let seeks = self.seeks();
            if seeks.len() == 0 { ReadState::Open }
            else {
                match seeks[0].2 {
                    Err(e) => ReadState::Failed(ReadOperation::Measure,e),
                    Ok(n) if seeks.len()==1 => ReadState::AtEnd(n),
                    Ok(n) => match seeks[1].2 {
                        Err(e) => ReadState::Failed(ReadOperation::Rewind(n),e),
                        Ok(_) => match self.stream {
                            None => ReadState::Rewound(n),
                            Some((reads, Ok(()))) => ReadState::Observed(n,collected(reads)),
                            Some((_, Err(e))) => ReadState::Failed(ReadOperation::Read(n),e),
                        }
                    }
                }
            }
        }

        pub(super) open spec fn seeks(&self) -> Seq<SeekCall> {
            seek_calls(&self.owner).skip(seek_calls(&self.initial).len() as int)
        }

        pub(super) open spec fn reads(&self) -> Seq<Transfer> {
            match self.stream { None => Seq::empty(), Some((rows,_)) => rows }
        }

        pub(super) open spec fn on_owner(&self,fd:int) -> bool {
            let seeks=self.seeks();
            &&& self.handle()==fd && slot(&self.initial)==fd && description(&self.initial)==description(&self.owner)
            &&& seek_calls(&self.initial).is_prefix_of(seek_calls(&self.owner))
            &&& seeks.len()<=2
            &&& forall|i:int| 0<=i<seeks.len() ==> {
                let (fd_,from,reply)=#[trigger] seeks[i];
                &&& fd_==fd && from==if i==0 {SeekFrom::End(0)} else {SeekFrom::Start(0)}
                &&& reply matches Err(e) ==> io_errno(&e) is Some
                &&& i+1<seeks.len() ==> reply is Ok
            }
            &&& self.stream matches Some((reads,result)) ==> seeks.len()==2 && seeks[1].2 is Ok
                && collection(reads,fd as i32,read_cap(seeks[0].2->Ok_0),
                    match result {Ok(())=>Ok(collected(reads)),Err(e)=>Err(e)})
        }

        pub(super) open spec fn stable(&self,image:Seq<u8>) -> bool {
            &&& image.len()<=u64::MAX
            &&& self.stream is Some ==> self.seeks()[1].2==Ok(0)
            &&& response_take::stable(self.reads(),image)
        }

        pub(super) open spec fn available(&self,image:Seq<u8>) -> bool {
            let seeks=self.seeks();
            let reads=self.reads();
            &&& self.stable(image)
            &&& !(self.stream matches Some((_,Err(e))) && io_errno(&e) is None)
            &&& forall|i:int| 0<=i<seeks.len() ==> {
                let (_,_,reply)=#[trigger] seeks[i];
                reply==Ok(if i==0 {image.len() as u64} else {0u64})

            }
            &&& forall|i:int| 0<=i<reads.len() ==>
                (#[trigger] reads[i].reply matches Err(e) ==> io_errno(&e)==Some(crate::transfers::libc::EINTR))
        }

        pub(super) proof fn available_length(&self,image:Seq<u8>)
            requires self.on_owner(self.handle()), self.available(image),
            ensures !(self.state() is Failed),
                self.state() matches ReadState::AtEnd(n) ==> n==image.len(),
                self.state() matches ReadState::Observed(n,_) ==> n==image.len(),
        {
            let seeks=self.seeks();
            if seeks.len()>0 { assert(seeks[0].2==Ok(image.len() as u64)); }
            if seeks.len()>1 { assert(seeks[1].2==Ok(0)); }
            let reads=self.reads();
            if reads.len()>0 { assert(reads[reads.len()-1].reply matches Err(e) ==> io_errno(&e)==Some(crate::transfers::libc::EINTR)); }
            assert(terminal_read_error(reads) is None);
        }

        pub(super) open spec fn accepted(&self) -> Seq<u8> { collected(self.reads()) }

        pub(super) proof fn contents(&self,image:Seq<u8>)
            requires self.on_owner(self.handle()),self.stable(image),
            ensures self.accepted().is_prefix_of(image),
                self.state() matches ReadState::Observed(n,data) ==> data==self.accepted() &&
                    data.len()==if n<image.len() { n+1 } else { image.len() as int },
        {
            let calls=self.reads();
            assert(calls.take(calls.len() as int) =~= calls);
            response_take::prefix(calls,image,calls.len() as int);
            if let ReadState::Observed(n,data) = self.state() {
                assert(self.seeks()[0].2==Ok(n));
                assert(self.stream matches Some((calls,Ok(()))) && calls==self.reads());
                assert(data.len() < read_cap(n) ==> response_take::reached_eof(calls));
            }
        }
    }
}
