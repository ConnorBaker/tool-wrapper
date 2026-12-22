//! Choose the child's launch group and the corresponding forwarding policy.

use std::{
    fs::{File, OpenOptions},
    io,
    os::unix::fs::OpenOptionsExt,
};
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

#[derive(Clone, Copy)]
#[repr(i32)]
pub(super) enum Stream {
    Stderr = 2,
    Stdin = 0,
    Stdout = 1,
}

proof_trait! {
    trait Terminal {
        spec {
            type Frame;
            spec fn owns(&self, tty: Self::Handle) -> bool;
            spec fn frame(&self, tty: Option<Self::Handle>) -> Self::Frame;
            spec fn retained(before: &Self, after: &Self) -> bool;
            proof fn retain(before: &Self, mid: &Self, after: &Self)
                requires Self::retained(before,mid), Self::retained(mid,after),
                ensures Self::retained(before,after);
            spec fn opened(before: &Self, after: &Self, tty: Option<Self::Handle>) -> bool;
            spec fn read_group(before: &Self, after: &Self, pgid: i32) -> bool;
            spec fn read_foreground(before: &Self, after: &Self, tty: Self::Handle, pgid: Option<i32>) -> bool;
            spec fn released(before: &Self, after: &Self, tty: Self::Handle) -> bool;
            spec fn probed(before: &Self, after: &Self, stream: Stream, terminal: bool) -> bool;
        }
        type Handle;

        fn open_tty(&mut self) -> (r: Option<Self::Handle>) {
            ensures Self::opened(old(self),final(self),r),
                Self::retained(old(self),final(self)),
                final(self).frame(r) == old(self).frame(None),
                r matches Some(tty) ==> final(self).owns(tty),
        }
        fn process_group(&mut self) -> (r: i32) {
            ensures Self::read_group(old(self),final(self),r),
                Self::retained(old(self),final(self)),
                forall|tty:Option<Self::Handle>| #[trigger] final(self).frame(tty) == old(self).frame(tty),
                forall|tty:Self::Handle| #[trigger] old(self).owns(tty) ==> final(self).owns(tty),
        }
        fn foreground_group(&mut self, tty: &Self::Handle) -> (r: Option<i32>) {
            requires old(self).owns(*tty),
            ensures Self::read_foreground(old(self),final(self),*tty,r),
                Self::retained(old(self),final(self)), final(self).owns(*tty),
                final(self).frame(Some(*tty)) == old(self).frame(Some(*tty)),
        }
        fn release_tty(&mut self, tty: Self::Handle) -> (r: ()) {
            requires old(self).owns(tty),
            ensures Self::released(old(self),final(self),tty),
                Self::retained(old(self),final(self)),
                final(self).frame(None) == old(self).frame(Some(tty)),
        }
        fn terminal_stream(&mut self, stream: Stream) -> (r: bool) {
            ensures Self::probed(old(self),final(self),stream,r),
                Self::retained(old(self),final(self)),
                final(self).frame(None) == old(self).frame(None),
        }
    }
}

verus! {
    // The probe prefix stops at the first terminal, in stderr/stdin/stdout order.
    pub(super) open spec fn standard_streams<T: Terminal>(before: &T, after: &T, found: bool) -> bool {
        exists|err: T, input: T, err_terminal: bool, input_terminal: bool| {
            &&& T::probed(before,&err,Stream::Stderr,err_terminal)
            &&& #[trigger] after_stderr(&err,after,&input,err_terminal,input_terminal,found)
        }
    }

    pub(super) open spec fn after_stderr<T: Terminal>(
        before: &T, after: &T, input: &T, err: bool, input_terminal: bool, found: bool,
    ) -> bool {
        if err { *after == *before && found }
        else {
            &&& T::probed(before,input,Stream::Stdin,input_terminal)
            &&& if input_terminal { *after == *input && found }
                else { T::probed(input,after,Stream::Stdout,found) }
        }
    }

    pub(super) open spec fn foreground_selected<T: Terminal>(
        closed: &T, after: &T, pgid: i32, fg: Option<i32>, selected: Group,
    ) -> bool {
        if fg == Some(pgid) {
            *after == *closed && selected == Group::Shared(pgid)
        } else {
            standard_streams(closed,after,selected is Shared)
                && (selected is Shared ==> selected == Group::Shared(pgid))
        }
    }

    pub(super) open spec fn after_group<T: Terminal>(
        queried: &T, after: &T, tty: T::Handle, pgid: i32, selected: Group,
    ) -> bool {
        if pgid <= 0 {
            T::released(queried,after,tty) && selected == Group::ChildLed
        } else {
            exists|observed: T, closed: T, fg: Option<i32>|
                #![trigger T::read_foreground(queried,&observed,tty,fg), T::released(&observed,&closed,tty)] {
                &&& T::read_foreground(queried,&observed,tty,fg)
                &&& T::released(&observed,&closed,tty)
                &&& foreground_selected(&closed,after,pgid,fg,selected)
            }
        }
    }

    pub(super) open spec fn after_open<T: Terminal>(
        opened: &T, after: &T, tty: Option<T::Handle>, selected: Group,
    ) -> bool {
        match tty {
            None => *after == *opened && selected == Group::ChildLed,
            Some(tty) => exists|queried: T, pgid: i32| {
                &&& #[trigger] T::read_group(opened,&queried,pgid)
                &&& after_group(&queried,after,tty,pgid,selected)
            },
        }
    }

    pub(super) open spec fn selection<T: Terminal>(before: &T, after: &T, selected: Group) -> bool {
        exists|opened: T, tty: Option<T::Handle>| {
            &&& #[trigger] T::opened(before,&opened,tty)
            &&& after_open(&opened,after,tty,selected)
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures
    standard_streams(old(io),final(io),r), T::retained(old(io),final(io)),
    final(io).frame(None) == old(io).frame(None),
))]
fn probe_standard<T: Terminal>(io: &mut T) -> bool {
    proof_decl! { let ghost before = *io; }
    let err = io.terminal_stream(Stream::Stderr);
    proof_decl! { let ghost checked_err = *io; }
    if err {
        proof! {
            assert(after_stderr(&checked_err,io,&checked_err,true,false,true));
            assert(standard_streams(&before,io,true));
        }
        return true;
    }
    let input = io.terminal_stream(Stream::Stdin);
    proof_decl! { let ghost checked_input = *io; }
    proof! { T::retain(&before,&checked_err,io); }
    if input {
        proof! {
            assert(after_stderr(&checked_err,io,&checked_input,false,true,true));
            assert(standard_streams(&before,io,true));
        }
        return true;
    }
    let output = io.terminal_stream(Stream::Stdout);
    proof! {
        T::retain(&before,&checked_input,io);
        assert(after_stderr(&checked_err,io,&checked_input,false,false,output));
        assert(standard_streams(&before,io,output));
    }
    output
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures selection(old(io),final(io),r), T::retained(old(io),final(io)),
        final(io).frame(None) == old(io).frame(None),
        r matches Group::Shared(pgid) ==> pgid > 0,
))]
pub(super) fn choose<T: Terminal>(io: &mut T) -> Group {
    proof_decl! { let ghost before = *io; }
    let tty = io.open_tty();
    proof_decl! { let ghost opened = *io; }
    let Some(tty) = tty else {
        proof! {
            assert(after_open(&opened,io,None,Group::ChildLed));
            assert(selection(&before,io,Group::ChildLed));
        }
        return Group::ChildLed;
    };
    let pgid = io.process_group();
    proof_decl! { let ghost queried = *io; let ghost handle = tty; }
    proof! {
        T::retain(&before,&opened,io);
        assert(io.frame(Some(handle)) == before.frame(None));
    }
    // An inherited process group may have no number in this PID namespace.
    let visible = pgid > 0;
    let foreground = if visible {
        io.foreground_group(&tty)
    } else {
        None
    };
    proof_decl! { let ghost observed = *io; }
    proof! {
        if visible {
            T::retain(&before,&queried,io);
        }
    }
    io.release_tty(tty);
    proof_decl! { let ghost closed = *io; }
    proof! { T::retain(&before,&observed,io); }
    if !visible {
        proof! {
            assert(after_group(&queried,io,handle,pgid,Group::ChildLed));
            assert(after_open(&opened,io,Some(handle),Group::ChildLed));
            assert(selection(&before,io,Group::ChildLed));
        }
        return Group::ChildLed;
    }
    // A background job with terminal streams can be foregrounded by its shell.
    let selected = if foreground == Some(pgid) || probe_standard(io) {
        Group::Shared(pgid)
    } else {
        Group::ChildLed
    };
    proof! {
        if foreground != Some(pgid) {
            T::retain(&before,&closed,io);
        }
        assert(foreground_selected(&closed,io,pgid,foreground,selected));
        assert(after_group(&queried,io,handle,pgid,selected));
        assert(after_open(&opened,io,Some(handle),selected));
        assert(selection(&before,io,selected));
    }
    selected
}

#[cfg_attr(verus_keep_ghost, verus_spec(ensures
    crate::std_command::group_requested(old(command),final(command),group.configured()),
))]
pub(super) fn configure(command: &mut std::process::Command, group: Group) {
    use std::os::unix::process::CommandExt;
    command.process_group(group.argument());
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
const NOCTTY: i32 = 256;

#[cfg(not(verus_keep_ghost))]
const _: () = {
    assert!(NOCTTY == libc::O_NOCTTY);
};

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures crate::std_terminal::returned(b"/dev/tty"@,true,256,r),
))]
#[inline]
pub(super) fn open_tty() -> io::Result<File> {
    let path = "/dev/tty";
    proof! {
        reveal_strlit("/dev/tty");
        reveal_byteslit(b"/dev/tty");
        crate::std_terminal::string_path(path);
        vstd::string::is_ascii_spec_bytes(path);
        assert(crate::std_terminal::pathname(path)->Some_0 =~= b"/dev/tty"@);
    }
    OpenOptions::new()
        .read(true)
        .custom_flags(NOCTTY)
        .open(path)
}
