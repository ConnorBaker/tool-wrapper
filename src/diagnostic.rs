//! The diagnostic submitted to the process's stderr lock.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(super) enum Line<N, E> {
    Startup(N, E),
    Exec(N, N, E),
    Producer(E),
    Scratch(N, E),
}

#[cfg(not(verus_keep_ghost))]
pub(super) fn stderr(line: Line<&std::ffi::OsStr, &std::io::Error>) {
    use std::io::{self, Write};
    use std::path::Path;

    let mut stderr = io::stderr().lock();
    let _ = match line {
        Line::Startup(name, error) => {
            writeln!(stderr, "{} wrapper: error: {error}", name.to_string_lossy())
        }
        Line::Exec(name, program, error) => writeln!(
            stderr,
            "{} wrapper: error: exec {}: {error}",
            name.to_string_lossy(),
            Path::new(program).display()
        ),
        Line::Producer(error) => writeln!(stderr, "wrapper: error launching producer: {error}"),
        Line::Scratch(path, error) => writeln!(
            stderr,
            "tool wrapper: cannot remove {}: {error}",
            crate::files::quoted_path(Path::new(path))
        ),
    };
}

verus! {

impl<E> Line<Seq<u8>,E> {
    pub(super) open spec fn text(self, lossy: spec_fn(Seq<u8>) -> Seq<u8>,
        quoted: spec_fn(Seq<u8>) -> Seq<u8>, display: spec_fn(E) -> Seq<u8>) -> Seq<u8> {
        match self {
            Self::Startup(name,error) => lossy(name) + b" wrapper: error: "@ + display(error) + b"\n"@,
            Self::Exec(name,program,error) => lossy(name) + b" wrapper: error: exec "@ + lossy(program)
                + b": "@ + display(error) + b"\n"@,
            Self::Producer(error) => b"wrapper: error launching producer: "@ + display(error) + b"\n"@,
            Self::Scratch(path,error) => b"tool wrapper: cannot remove "@ + quoted(path)
                + b": "@ + display(error) + b"\n"@,
        }
    }
}

impl<N,E> Line<N,E> {
    pub(super) open spec fn map<N2,E2>(self, name: spec_fn(N) -> N2, error: spec_fn(E) -> E2) -> Line<N2,E2> {
        match self {
            Self::Startup(n,e) => Line::Startup(name(n),error(e)),
            Self::Exec(n,p,e) => Line::Exec(name(n),name(p),error(e)),
            Self::Producer(e) => Line::Producer(error(e)),
            Self::Scratch(p,e) => Line::Scratch(name(p),error(e)),
        }
    }
}

}
