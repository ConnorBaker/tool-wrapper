//! Choose the child's launch group and the corresponding forwarding policy.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[derive(Clone, Copy)]
pub(super) enum Group {
    Shared(i32),
    ChildLed,
}

verus! {
    impl Group {
        pub(super) open spec fn configured(self) -> i32 {
            match self { Self::Shared(pgid) => pgid, Self::ChildLed => 0 }
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Group {
    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == (self is Shared),))]
    pub(super) fn shared(self) -> bool {
        matches!(self, Self::Shared(_))
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r == self.configured(),
    ))]
    pub(super) fn argument(self) -> i32 {
        match self {
            Self::Shared(pgid) => pgid,
            Self::ChildLed => 0,
        }
    }
}

pub(super) enum Stream {
    Stderr,
    Stdin,
    Stdout,
}

proof_trait! {
    trait Terminal {
        spec {
            spec fn tty(&self) -> Option<Self::Handle>;
            spec fn pgid(&self) -> i32;
            spec fn foreground(&self, tty: Self::Handle) -> Option<i32>;
            spec fn interactive(&self, stream: Stream) -> bool;
        }
        type Handle;
        fn open_tty(&self) -> (r: Option<Self::Handle>) { ensures r == self.tty(), }
        fn process_group(&self) -> (r: i32) { ensures r == self.pgid(), }
        fn foreground_group(&self, tty: Self::Handle) -> (r: Option<i32>) {
            ensures r == self.foreground(tty),
        }
        fn terminal_stream(&self, stream: Stream) -> (r: bool) { ensures r == self.interactive(stream), }
    }
}

verus! {
    pub(super) open spec fn chosen<T: Terminal + ?Sized>(io: &T) -> Group {
        match io.tty() {
            Some(tty) if io.pgid() > 0 && (io.foreground(tty) == Some(io.pgid()) || io.interactive(Stream::Stderr)
                || io.interactive(Stream::Stdin) || io.interactive(Stream::Stdout)) => Group::Shared(io.pgid()),
            _ => Group::ChildLed,
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == chosen(io), r matches Group::Shared(pgid) ==> pgid > 0,))]
pub(super) fn choose<T: Terminal>(io: &T) -> Group {
    let Some(tty) = io.open_tty() else {
        return Group::ChildLed;
    };
    let pgid = io.process_group();
    // A group inherited from an outer PID namespace may have no local number.
    if pgid <= 0 {
        return Group::ChildLed;
    }
    // A background job with terminal streams can be foregrounded by its shell.
    if io.foreground_group(tty) == Some(pgid)
        || io.terminal_stream(Stream::Stderr)
        || io.terminal_stream(Stream::Stdin)
        || io.terminal_stream(Stream::Stdout)
    {
        Group::Shared(pgid)
    } else {
        Group::ChildLed
    }
}
