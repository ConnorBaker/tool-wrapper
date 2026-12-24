//! Which file a scanned field asks the walker to read.

use super::{
    model::Address,
    observations::{History, Reply},
};
use vstd::prelude::*;

verus! {
    pub(super) open spec fn directory(relative:bool,source:Option<Seq<u8>>) -> Option<Seq<u8>> {
        match source {
            Some(path) if relative => crate::path_coordinates::parent_bytes(path),
            _ => None,
        }
    }

    // Before opening, the last field selects a child of this occurrence.
    // Use its decoded filename or the original operand slice. A relative
    // grammar resolves it against the file actually read by the parent.
    pub(super) open spec fn request(log:History,relative:bool) -> Option<(Address,Seq<u8>)> {
        if log.len() == 0 { None }
        else if let Reply::Field(at,group,cursor,Ok(Some(field))) = log.last() {
            let input = at.bytes;
            if field.valid(cursor,input.len()) {
                let path = field.filename(input);
                Some((at.context.at.push((group,field.span.start as int)),
                    crate::unix_path::rebased(directory(relative,at.context.source),path).unwrap_or(path)))
            } else { None }
        } else { None }
    }

    pub(super) open spec fn child(log:History,relative:bool) -> Address {
        request(log,relative)->Some_0.0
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
