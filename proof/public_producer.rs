//! Connect the library producer wrappers to their checked operations.

use crate::completion::{self, Completion, ExitIo, Resources};
use crate::direct::{self, DirectEditOutcome, Output};
use crate::generated_file::{DirectEditError, inner, public_result};
use crate::producer::{self, RunResult, Runner};
use crate::unix_path;
use vstd::prelude::*;

verus! {

    fn complete<E,C: FnOnce() -> Result<(),E>>(callback: C) -> (result: Result<(),E>)
        requires callback.requires(()),
        ensures callback.ensures((),result),
    {
        include!(concat!(env!("PUBLIC_PRODUCER"), "/complete.rs"))
    }

    fn run_then<R: Runner, G: Completion<C, Scratch=R::Scratch, Error=R::Error>, I: ExitIo, C>(
        runner: &mut R, resources: &mut G, exit: &mut I, command: R::Command, scratch: R::Scratch, complete: C,
    ) -> (result: Result<i32,R::Error>)
        requires old(runner).run() is None, old(resources).state() is Pending, old(exit).phase() is Ready,
        ensures final(runner).run() matches Some((cmd,lease,report)) && cmd == command && lease == scratch
            && completion::completed(report.result(),final(resources).state(),complete,final(exit).phase(),result),
    {
        include!(concat!(env!("PUBLIC_PRODUCER"), "/run-then.rs"))
    }

    trait Command {
        spec fn cwd(&self) -> Option<Seq<u8>>;

        fn get_current_dir(&self) -> (dir: Option<&[u8]>)
            ensures match dir { Some(view) => self.cwd() == Some(view@), None => self.cwd() is None };
    }

    type Edited<E> = DirectEditOutcome<RunResult<E>>;
    type Edit<E> = Result<Edited<E>, DirectEditError<Vec<u8>,E>>;

    fn edit_after<F,R,G,H,C,S>(fs: &mut F, runner: &mut R, resources: &mut G,
        command: R::Command, path: Vec<u8>, editor: C) -> (result: Edit<R::Error>)
        where R: Runner<Scratch=Option<S>>, F: Output<Vec<u8>,H,C,R::Error>,
            G: for<'p> Resources<(&'p Vec<u8>,Option<crate::file_identity::Version>,C), Error=R::Error,Scratch=Option<S>>,
        requires old(fs).events().len() == 0, old(runner).run() is None, old(resources).state() is Pending,
        ensures public_result(path,inner(result),result),
            direct::produced(final(fs).events(),path,command,None,editor,final(runner).run(),inner(result)),
    {
        include!(concat!(env!("PUBLIC_PRODUCER"), "/edit-after.rs"))
    }

    spec fn coordinate(cwd: Option<Seq<u8>>, output: Seq<u8>) -> Seq<u8> {
        match cwd {
            Some(dir) if output.len() > 0 && output[0] != b'/' => unix_path::prefix(dir) + output,
            _ => output,
        }
    }

    fn edit_output<F,R,G,H,C,S>(fs: &mut F, runner: &mut R, resources: &mut G,
        command: R::Command, output: Vec<u8>, edit: C) -> (result: Edit<R::Error>)
        where R: Runner<Scratch=Option<S>>, R::Command: Command, F: Output<Vec<u8>,H,C,R::Error>,
            G: for<'p> Resources<(&'p Vec<u8>,Option<crate::file_identity::Version>,C), Error=R::Error,Scratch=Option<S>>,
        requires old(fs).events().len() == 0, old(runner).run() is None, old(resources).state() is Pending,
        ensures ({
            let path = coordinate(command.cwd(), output@);
            &&& result matches Err(error) ==> error.path@ == path
            &&& final(fs).events().len() > 0
            &&& final(fs).events()[0] matches direct::Event::Lookup(resolved, _) && resolved@ == path
                && direct::produced(final(fs).events(),resolved,command,None,edit,final(runner).run(),inner(result))
        }),
    {
        include!(concat!(env!("PUBLIC_PRODUCER"), "/edit-output.rs"))
    }
}
