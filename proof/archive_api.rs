//! Archive opening, physical reads, and the thin visitor under their I/O contracts.

use crate::{header, layout};
use vstd::prelude::verus_verify;

#[path = "../src/archive/read.rs"]
#[verus_verify]
mod read;

#[path = "archive_thin_api.rs"]
mod thin_api;
