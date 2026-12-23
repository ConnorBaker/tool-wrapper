//! How a field changes when its target is rebased or staged.

#[cfg(verus_keep_ghost)]
use {
    super::{
        chronology as order,
        model::Address,
        observations::{self as obs, History, Reply},
    },
    crate::byte_edits::ByteEdits,
    vstd::prelude::*,
};

pub(super) enum PathEdit<P = Vec<u8>> {
    Keep,
    Rebase(P),
    Stage(P),
}

verus! {
    pub(super) open spec fn pending(edits:&ByteEdits<'_>,changed:bool) -> order::Edit {
        if changed { PathEdit::Stage(edits.value()) }
        else if edits.cursor() is Some { PathEdit::Rebase(edits.value()) }
        else { PathEdit::Keep }
    }

    pub(super) open spec fn unchanged(rebased:Option<Seq<u8>>) -> PathEdit<Seq<u8>> {
        match rebased {Some(path) => PathEdit::Rebase(path), None => PathEdit::Keep}
    }

    pub(super) open spec fn meaning(edit: PathEdit) -> PathEdit<Seq<u8>> {
        match edit { PathEdit::Keep => PathEdit::Keep, PathEdit::Rebase(v) => PathEdit::Rebase(v@), PathEdit::Stage(v) => PathEdit::Stage(v@) }
    }

    pub(super) open spec fn rebase_value(value: Option<Vec<u8>>) -> Option<Seq<u8>> {
        match value { Some(path) => Some(path@), None => None }
    }

    pub(super) open spec fn resolved(base: Option<Seq<u8>>, spelling: Seq<u8>) -> Seq<u8> {
        match base {
            Some(dir) if !super::load::absolute_path(spelling) => crate::unix_path::prefix(dir) + spelling,
            _ => spelling,
        }
    }

    pub(super) open spec fn directory(relative:bool,source:Option<Seq<u8>>) -> Option<Seq<u8>> {
        match source {
            Some(path) if relative => crate::path_coordinates::parent_bytes(path),
            _ => None,
        }
    }

    pub(super) open spec fn operand(log:History,at:Address,group:int) -> Option<(Seq<u8>,Option<u8>)> {
        match obs::lookup(log,(at,obs::Site::Group(group))) {
            Some(Reply::Group(_,_,Some((_,_,obs::Shape::Fields(input,sep))))) => Some((input,sep)),
            _ => None,
        }
    }

    // Before opening, the last field selects a child of this occurrence.
    // Use its decoded filename or the original operand slice. A relative
    // grammar resolves it against the file actually read by the parent.
    pub(super) open spec fn request(log:History,relative:bool) -> Option<(Address,Seq<u8>)> {
        if log.len() == 0 { None }
        else if let Reply::Field(at,group,cursor,Ok(Some(field))) = log.last() {
            match operand(log,at,group) {
                Some((input,_)) if field.valid(cursor,input.len()) => Some((
                    at.push((group,field.span.start as int)),
                    resolved(directory(relative,obs::origin(log,at)),field.filename(input)),
                )),
                _ => None,
            }
        } else { None }
    }

    #[verifier::opaque]
    pub(super) open spec fn follows(log:History,reply:Reply,relative:bool) -> bool {
        match reply {
            Reply::Read(at,path,data) => request(log,relative) == Some((at,path))
                && (data matches Some(input) ==> super::load::opened(input,relative,path)),
            _ => true,
        }
    }

}
