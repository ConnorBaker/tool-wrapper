//! Observe command bytes and the two wrapper hook registrations together.
use super::*;
use crate::{
    caller, caller_hook, command_words,
    inheritance::{Hook, HookTarget},
    staged::{OpenFile, Owners},
};
use vstd::std_specs::iter::IteratorSpec;

verus! {

struct Captures<F:OpenFile>(Vec<Hook<F>>);
impl<F:OpenFile> HookTarget for Captures<F> {
    // This target holds hooks only. Physical keeps byte validation on its Unix command.
    closed spec fn rejects_input(&self) -> bool { false }
    type Streams = ();
    closed spec fn stdio(&self) -> () { () }
    type Image = Seq<Seq<F>>;
    closed spec fn image(&self) -> Self::Image { self.captures() }
    closed spec fn with_lease(image:Self::Image,owners:Seq<F>) -> Self::Image { image.push(owners) }
    type File=F;
    closed spec fn invocation(&self) -> (int,Option<i32>) { (0,None) }
    closed spec fn captures(&self)->Seq<Seq<F>> {
        self.0@.map_values(|h:Hook<F>|h.owners())
    }
    type Registration=Hook<F>;
    closed spec fn registrations(&self)->Seq<Hook<F>> { self.0@ }
    closed spec fn snapshot(entry:Hook<F>)->Option<Hook<F>> { Some(entry) }
    fn install(&mut self,hook:Hook<F>) {
        self.0.push(hook);
        proof { broadcast use Seq::lemma_push_map_commute; assert(self.0@.drop_last() =~= old(self).0@); }
    }
}


pub(crate) struct Physical<F: OpenFile> {
    command: StdCommand,
    owners: Captures<F>,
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

impl<F:OpenFile> Physical<F> {
    pub(crate) closed spec fn caller_snapshot(&self)->CallerState { self.caller }
    pub(crate) closed spec fn captured(&self)->Seq<Seq<F>> { self.owners.captures() }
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
        owners: Seq<F>, tail: Seq<Seq<u8>>) -> bool {
        &&& self.readable() && self.fresh_group()
        &&& self.output() == expected(program,first,tail)
        &&& self.caller_snapshot() == state && self.restores(state)
        &&& self.captured() == if owners.len()==0 { Seq::empty() } else { seq![owners] }
    }
}

pub(crate) fn assemble<'a, F: OpenFile>(
    program: &[u8], first: &[u8], state: CallerState, inputs: Owners<F>,
    args: impl Iterator<Item = &'a [u8]>,
) -> (r: Physical<F>)
    requires args.obeys_prophetic_iter_laws(), args.decrease() is Some,
    ensures args.produces().all(|p| p),
        r.matches(program@,first@,state,inputs.0@,args.remaining().map_values(|w:&[u8]| w@)),
{
    let mut hooks = Ghost(None);
    let (command, (), owners) = command_words::command(program, first, args,
        |mut command: StdCommand| -> (r: (StdCommand, ()))
            ensures command_words::same_words(&command,&r.0),
                words::process_group(&r.0) == words::process_group(&command),
                words::callbacks(&command).len() == 0 ==> caller_hook::installed(&r.0,state),
        {
            state.restore(&mut command);
            (command, ())
        },
        |command: StdCommand| -> (r: (StdCommand, Captures<F>))
            ensures r.0 == command,
                r.1.captures() == if inputs.0.len()==0 { Seq::empty() } else { seq![inputs.0@] },
        {
            let mut owners = Captures(Vec::new());
            proof { assert(owners.captures() =~= Seq::<Seq<F>>::empty()); }
            crate::inheritance::attach(&mut owners,inputs.0);
            (command, owners)
        }, &mut hooks);
    let out = Physical { command, owners, caller:state };
    proof {
        let (bare,restored,inherited) = hooks@->Some_0;
        assert(caller_hook::installed(&restored,state));
        assert(out.matches(program@,first@,state,inputs.0@,args.remaining().map_values(|w:&[u8]| w@)));
    }
    out
}

pub(crate) fn assemble_slice<F: OpenFile>(
    program: &[u8], first: &[u8], state: CallerState, inputs: Owners<F>,
    args: &[Vec<u8>],
) -> (r: Physical<F>)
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

impl Physical<crate::native_pipes::Lease> {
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
        let Physical { command, owners, caller } = self;
        let restore = if caller::needs_restore(caller) { Some(caller) } else { None };
        let Captures(mut staged) = owners;
        let ghost old_hooks = staged@;
        assert(staged.len() == self.captured().len());
        let hook = if staged.is_empty() { None } else { staged.pop() };
        assert(self.captured() =~= match hook {
            Some(hook) => seq![hook.owners()],
            None => Seq::empty(),
        }) by {
            if hook is Some {
                assert(old_hooks.len() == 1 && old_hooks[0] == hook->Some_0);
            }
        };
        crate::native_pipes::Command::from_tool(CommandLine { command },saw_nul,restore,hook,identity)
    }
}
}

pub(crate) use command_words::rejected;
