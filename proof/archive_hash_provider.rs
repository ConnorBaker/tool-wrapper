//! Carry one hash builder and the complete archive field into the pinned hash.

use super::Key;
use vstd::{
    bytes::{spec_u64_to_le_bytes, u64_to_le_bytes},
    prelude::*,
    slice::slice_subrange,
};

verus! {

#[derive(Clone, Copy)]
pub(in crate::archive_api::thin_api) struct Seed {
    pub(in crate::archive_api::thin_api) k0:u64,
    pub(in crate::archive_api::thin_api) k1:u64,
}

pub(in crate::archive_api::thin_api) open spec fn prefix(len:usize) -> Seq<u8> {
    spec_u64_to_le_bytes(len as u64)
}

pub(in crate::archive_api::thin_api) open spec fn field_hash<P:Provider>(io:&P, seed:Seed, key:Key) -> u64 {
    io.digest(seed,prefix(16) + key@)
}

// SipHash's key initialization, state transition and finish are the primitive
// contract. Only equality on identical seeded byte streams is required.
pub(in crate::archive_api::thin_api) trait Provider: Sized {
    type Sip;
    spec fn keys(&self, state:&Self::Sip) -> Seed;
    spec fn stream(&self, state:&Self::Sip) -> Seq<u8>;
    spec fn digest(&self, seed:Seed, bytes:Seq<u8>) -> u64;

    fn new_seed(&self) -> Seed;
    fn start(&self, key0:u64, key1:u64) -> (r:Self::Sip)
        ensures self.keys(&r) == (Seed {k0:key0,k1:key1}), self.stream(&r) == Seq::<u8>::empty();
    fn write(&self, state:&mut Self::Sip, bytes:&[u8])
        ensures self.keys(final(state)) == self.keys(old(state)),
            self.stream(final(state)) == self.stream(old(state)) + bytes@;
    fn finish(&self, state:&Self::Sip) -> (r:u64)
        ensures r == self.digest(self.keys(state),self.stream(state));
}

pub(super) fn default_builder<P:Provider>(io:&P) -> Seed
{ native!("hash_default_builder") }

fn new_hasher<P:Provider>(io:&P, seed:Seed) -> (r:P::Sip)
    ensures io.keys(&r) == seed, io.stream(&r) == Seq::<u8>::empty(),
{ native!("hash_build_hasher") }

fn write_usize<P:Provider>(io:&P, state:&mut P::Sip, i:usize)
    ensures io.keys(final(state)) == io.keys(old(state)),
        io.stream(final(state)) == io.stream(old(state)) + prefix(i),
{
    proof { vstd::bytes::lemma_auto_spec_u64_to_from_le_bytes(); }
    native!("hash_write_usize")
}

fn write_length<P:Provider>(io:&P, state:&mut P::Sip, len:usize)
    ensures io.keys(final(state)) == io.keys(old(state)),
        io.stream(final(state)) == io.stream(old(state)) + prefix(len),
{ native!("hash_write_length") }

fn numeric_bytes<P:Provider>(io:&P, data:&[u8], state:&mut P::Sip)
    ensures io.keys(final(state)) == io.keys(old(state)),
        io.stream(final(state)) == io.stream(old(state)) + data@,
{ native!("hash_numeric_slice") }

fn slice_hash<P:Provider>(io:&P, data:&[u8], state:&mut P::Sip)
    ensures io.keys(final(state)) == io.keys(old(state)),
        io.stream(final(state)) == io.stream(old(state)) + (prefix(data.len()) + data@),
{
    let ghost before = io.stream(state);
    native!("hash_slice");
    assert(io.stream(state) =~= before + (prefix(data.len()) + data@));
}

fn array_hash<P:Provider>(io:&P, key:&Key, state:&mut P::Sip)
    ensures io.keys(final(state)) == io.keys(old(state)),
        io.stream(final(state)) == io.stream(old(state)) + (prefix(16) + key@),
{ native!("hash_array") }

fn hash_one<P:Provider>(io:&P, seed:Seed, x:&Key) -> (r:u64)
    ensures r == field_hash(io,seed,*x),
{ native!("hash_one") }

pub(super) fn make_hash<P:Provider>(io:&P, seed:Seed, val:&Key) -> (r:u64)
    ensures r == field_hash(io,seed,*val),
{ native!("hash_make_hash") }

pub(super) fn invoke_rehash<P:Provider>(io:&P, seed:Seed, val:&(Key,())) -> (r:u64)
    ensures r == field_hash(io,seed,val.0),
{ native!("hash_make_hasher") }

}
