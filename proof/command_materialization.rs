//! Observe command bytes and the two wrapper hook registrations together.
use super::*;
use crate::{caller, caller_hook, command_words, inheritance::Hook, staged::InputFiles};
use vstd::std_specs::iter::IteratorSpec;

verus! {

pub(crate) struct Physical {
    command: StdCommand,
    hook: Option<Hook>,
    caller: CallerState,
}

pub(crate) struct Receipt {
    pub(crate) program: Seq<u8>,
    pub(crate) argv0: Seq<u8>,
    pub(crate) arguments: Seq<Seq<u8>>,
    pub(crate) error: Option<Seq<char>>,
}

pub(crate) open spec fn expected(p:Seq<u8>,first:Seq<u8>,words:Seq<Seq<u8>>)->Receipt {
    Receipt{program:native_word(p),argv0:native_word(first),arguments:words.map_values(|w:Seq<u8>|native_word(w)),
        error:if rejected(p,first,words) {Some("nul byte found in provided data"@)} else {None}}
}

impl Physical {
    pub(crate) closed spec fn caller_snapshot(&self)->CallerState { self.caller }
    pub(crate) closed spec fn captured(&self)->Seq<Seq<std::fs::File>> {
        match self.hook { Some(h) => seq![h.owners()], None => Seq::empty() }
    }
    #[verifier::prophetic]
    pub(crate) closed spec fn restores(&self,state:CallerState)->bool {
        caller_hook::installed(&self.command,state)
    }
    pub(crate) closed spec fn output(&self)->Receipt {
        Receipt{program:words::program(&self.command),argv0:words::first(&self.command),
            arguments: words::tail(&self.command),
            error:if words::rejected(&self.command) {Some("nul byte found in provided data"@)} else {None}}
    }
    pub(crate) closed spec fn readable(&self)->bool { words::readable(&self.command) }
    pub(crate) closed spec fn fresh_group(&self)->bool { words::process_group(&self.command) is None }

    #[verifier::prophetic]
    pub(crate) open spec fn matches(&self, program: Seq<u8>, first: Seq<u8>, state: CallerState,
        owners: Seq<std::fs::File>, tail: Seq<Seq<u8>>) -> bool {
        &&& self.readable() && self.fresh_group()
        &&& self.output() == expected(program,first,tail)
        &&& self.caller_snapshot() == state && self.restores(state)
        &&& self.captured() == if owners.len()==0 { Seq::empty() } else { seq![owners] }
    }
}

pub(crate) fn assemble<'a>(
    program: &[u8], first: &[u8], state: CallerState, inputs: InputFiles,
    args: impl Iterator<Item = &'a [u8]>,
) -> (r: Physical)
    requires args.obeys_prophetic_iter_laws(), args.decrease() is Some,
    ensures args.produces().all(|p| p),
        r.matches(program@,first@,state,inputs.0@,args.remaining().map_values(|w:&[u8]| w@)),
{
    let mut hook = None;
    let command = command_words::command(program,first,args,state,inputs.0,&mut hook);
    Physical { command, hook, caller:state }
}

pub(crate) fn assemble_slice(
    program: &[u8], first: &[u8], state: CallerState, inputs: InputFiles,
    args: &[Vec<u8>],
) -> (r: Physical)
    ensures r.matches(program@,first@,state,inputs.0@,args@.map_values(|w:Vec<u8>| w@)),
{
    let words = command_words::borrowed(args);
    let r = assemble(program,first,state,inputs,words);
    proof { assert(words.remaining().map_values(|w:&[u8]| w@) =~= args@.map_values(|w:Vec<u8>| w@)); }
    r
}

pub(crate) fn contains_nul(program: &[u8], first: &[u8], args: &[Vec<u8>]) -> (r:bool)
    ensures r == rejected(program@,first@,args@.map_values(|w:Vec<u8>| w@)),
{
    if !safe_string(program) || !safe_string(first) { return true; }
    for i in 0..args.len()
        invariant forall|j:int| 0 <= j < i ==> !((#[trigger] args@[j])@).contains(0u8),
    {
        if !safe_string(args[i].as_slice()) {
            assert(args@.map_values(|w:Vec<u8>| w@)[i as int] == args@[i as int]@);
            return true;
        }
    }
    false
}

impl Physical {
    pub(crate) fn into_native(self, identity:Ghost<int>, saw_nul:bool) -> (r:crate::native_pipes::Command)
        requires self.readable(), self.fresh_group(), self.captured().len() <= 1, saw_nul == (self.output().error is Some),
        ensures r.identity@ == identity@, r.captures() == self.captured(),
            r.line.readable(), r.line.program() == self.output().program,
            r.line.argv() == seq![self.output().argv0] + self.output().arguments,
            r.saw_nul == (self.output().error is Some), r.line.rejects() == r.saw_nul,
            r.tool_caller(if caller::restore_needed(self.caller_snapshot()) {Some(self.caller_snapshot())} else {None}),
            r.line.restores(self.caller_snapshot()) == self.restores(self.caller_snapshot()),
            crate::supervised_command::environment(&r.env,None), r.pgroup() is None && r.cwd is None,
            r.credentials.uid is None && r.credentials.gid is None,
            r.stdin is None && r.stdout is None && r.stderr is None,
    {
        let Physical { command, hook, caller } = self;
        let restore = if caller::needs_restore(caller) { Some(caller) } else { None };
        crate::native_pipes::Command::from_tool(CommandLine { command },saw_nul,restore,hook,identity)
    }
}
}

pub(crate) use command_words::rejected;
