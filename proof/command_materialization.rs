//! Physical Unix command words produced by public Tool command construction.
use super::*;
use crate::{
    command_words::{self, Image, Setting},
    entry::Executable,
    inheritance::{Hook, HookTarget},
    staged::{OpenFile, Owners},
};
use std::sync::Arc;

verus! {

type Settings<F> = Seq<Setting<Owners<Arc<F>>>>;

spec fn zero<F>(program:Seq<u8>, settings:Settings<F>)->Seq<u8> {
    let names=settings.filter(|s:Setting<Owners<Arc<F>>>| s is Arg0);
    native_word(if names.len()==0 {program} else {names.last()->Arg0_0})
}

spec fn arguments<F>(settings:Settings<F>)->Seq<Seq<u8>> {
    settings.filter(|s:Setting<Owners<Arc<F>>>|s is Arg)
        .map_values(|s:Setting<Owners<Arc<F>>>|native_word(s->Arg_0))
}

spec fn installs<F>(s:Setting<Owners<Arc<F>>>)->bool {
    s matches Setting::Inherit(owners) && owners.0.len()>0
}
spec fn retained<F>(log:Settings<F>)->Seq<Seq<Arc<F>>> {
    log.filter(|s|installs(s)).map_values(|s:Setting<Owners<Arc<F>>>|s->Inherit_0.0@)
}
spec fn restores<F>(s:Setting<Owners<Arc<F>>>)->bool {
    s matches Setting::Restore(state) && caller::restore_needed(state)
}
spec fn callers<F>(log:Settings<F>)->Seq<CallerState> {
    log.filter(|s|restores(s)).map_values(|s:Setting<Owners<Arc<F>>>|s->Restore_0)
}

spec fn unacceptable<F>(s:Setting<Owners<Arc<F>>>)->bool {
    match s { Setting::Arg0(w)|Setting::Arg(w)=>!nul_free(w), _=>false }
}

spec fn invalid<F>(program:Seq<u8>,settings:Settings<F>)->bool {
    !nul_free(program) || exists|i:int| 0<=i<settings.len() && unacceptable(#[trigger] settings[i])
}

proof fn extend<F>(p:Seq<u8>, prior:Settings<F>, s:Setting<Owners<Arc<F>>>)
    ensures zero(p,prior.push(s)) == if s is Arg0 {native_word(s->Arg0_0)} else {zero(p,prior)},
        arguments(prior.push(s)) == if s is Arg {arguments(prior).push(native_word(s->Arg_0))} else {arguments(prior)},
        invalid(p,prior.push(s)) == (invalid(p,prior) || unacceptable(s)),
        retained(prior.push(s)) == if installs(s) {retained(prior).push(s->Inherit_0.0@)} else {retained(prior)},
        callers(prior.push(s)) == if restores(s) {callers(prior).push(s->Restore_0)} else {callers(prior)},
{
    prior.lemma_filter_push(s,|s:Setting<Owners<Arc<F>>>|s is Arg0);
    prior.lemma_filter_push(s,|s:Setting<Owners<Arc<F>>>|s is Arg);
    prior.lemma_filter_push(s,|s|installs(s));
    prior.lemma_filter_push(s,|s|restores(s));
    broadcast use Seq::lemma_push_map_commute;
    if unacceptable(s) { assert(prior.push(s)[prior.len() as int] == s); }
    if invalid(p,prior.push(s)) && nul_free(p) {
        let i=choose|i:int| 0<=i<prior.push(s).len() && unacceptable(#[trigger] prior.push(s)[i]);
        if i<prior.len() {assert(prior[i]==prior.push(s)[i]);}
    }
    if invalid(p,prior) && nul_free(p) {
        let i=choose|i:int| 0<=i<prior.len() && unacceptable(#[trigger] prior[i]);
        assert(prior[i]==prior.push(s)[i]);
    }
}

struct Captures<F:OpenFile>(Vec<Hook<F>>);
impl<F:OpenFile> HookTarget for Captures<F> {
    // This target holds hooks only. Physical keeps byte validation on its Unix command.
    closed spec fn rejects_input(&self) -> bool { false }
    type Streams = ();
    closed spec fn stdio(&self) -> () { () }
    type Image = Seq<Seq<Arc<F>>>;
    closed spec fn image(&self) -> Self::Image { self.captures() }
    closed spec fn with_lease(image:Self::Image,owners:Seq<Arc<F>>) -> Self::Image { image.push(owners) }
    type File=F;
    closed spec fn invocation(&self) -> (int,Option<i32>) { (0,None) }
    closed spec fn captures(&self)->Seq<Seq<Arc<F>>> {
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

pub(crate) struct Physical<F:OpenFile> {
    unix:Command, owners:Captures<F>, program:Ghost<Seq<u8>>, log:Ghost<Settings<F>>,
}

impl<F:OpenFile> Physical<F> {
    spec fn faithful(&self)->bool {
        let p=self.program@;
        let log=self.log@;
        let slots=self.unix.argv();
        &&& self.unix.program()==native_word(p)
        &&& self.unix.inherited_options()
        &&& self.unix.hooks()==callers(log)
        &&& self.owners.captures()==retained(log)
        &&& self.unix.saw_nul==invalid(p,log)
        &&& terminated(slots)
        &&& slots.len()==2+arguments(log).len()
        &&& slots[0] matches Some(w) && w@==zero(p,log)
        &&& forall|i:int| 0<=i<arguments(log).len() ==>
            ((#[trigger] slots[1+i]) matches Some(w) && w@==arguments(log)[i])
    }


}

impl<F:OpenFile> Executable for Physical<F> {
    closed spec fn program(&self)->Seq<u8> {self.program@}
}

impl<F:OpenFile> Image for Physical<F> {
    type Inputs=Owners<Arc<F>>;
    closed spec fn materialized(&self)->bool {self.faithful()}
    closed spec fn settings(&self)->Settings<F> {self.log@}
    fn create(program:&[u8])->Self {
        let unix=Command::new(program);
        let owners=Captures(Vec::new());
        proof {
            let start=Settings::<F>::empty();
            assert(owners.captures() =~= retained(start));
            assert(unix.hooks() =~= callers(start));
        }
        Self{unix,owners,program:Ghost(program@),log:Ghost(Seq::empty())}
    }
    fn arg0(&mut self,w:&[u8]) {
        proof {extend(self.program@,self.log@,Setting::Arg0(w@));}
        let ghost slots=self.unix.argv();
        self.unix.set_arg_0(w);
        proof {
            self.log=Ghost(self.log@.push(Setting::Arg0(w@)));
            assert forall|i:int| 0<=i<arguments(self.log@).len() implies
                ((#[trigger] self.unix.argv()[1+i]) matches Some(v) && v@==arguments(self.log@)[i]) by {
                assert(self.unix.argv()[1+i]==slots[1+i]);
            }
        }
    }
    fn argument(&mut self,w:&[u8]) {
        proof {extend(self.program@,self.log@,Setting::Arg(w@));}
        let ghost slots=self.unix.argv();
        self.unix.arg(w);
        proof {
            self.log=Ghost(self.log@.push(Setting::Arg(w@)));
            assert(self.unix.argv()[0]==slots.drop_last()[0]);
            assert forall|i:int| 0<=i<arguments(self.log@).len() implies
                ((#[trigger] self.unix.argv()[1+i]) matches Some(v) && v@==arguments(self.log@)[i]) by {
                if i+2<slots.len() {
                    assert(self.unix.argv()[1+i]==slots.drop_last()[1+i]);
                }
            }
        }
    }
    fn restore(&mut self,state:CallerState) {
        proof {extend(self.program@,self.log@,Setting::Restore(state));}
        let ghost before=self.unix.hooks();
        self.unix.restore(state);
        proof {assert(self.unix.hooks() =~= if caller::restore_needed(state) {before.push(state)} else {before});}
        proof {self.log=Ghost(self.log@.push(Setting::Restore(state)));}
    }
    fn inherit(&mut self,inputs:&Owners<Arc<F>>) {
        proof {extend(self.program@,self.log@,Setting::Inherit(*inputs));}
        crate::public_exec::inherit(&mut self.owners,inputs);
        proof {self.log=Ghost(self.log@.push(Setting::Inherit(*inputs)));}
    }
}
}

verus! {

pub(crate) open spec fn rejected(program:Seq<u8>, first:Seq<u8>, words:Seq<Seq<u8>>)->bool {
    !nul_free(program) || !nul_free(first) || exists|i:int| 0<=i<words.len() && !nul_free(#[trigger] words[i])
}

// For a Tool command, private setup operations add no argument. Every supplied
// argument occupies one physical slot even when its contents are empty or invalid.
proof fn recipe<F:OpenFile>(p:Seq<u8>,a:Seq<u8>,state:CallerState,owners:Owners<Arc<F>>,words:Seq<Seq<u8>>)
    ensures ({
        let log=command_words::settings(a,state,owners,words);
        &&& zero(p,log)==native_word(a)
        &&& arguments(log)==words.map_values(|w:Seq<u8>|native_word(w))
        &&& invalid(p,log)==rejected(p,a,words)
        &&& callers(log)==caller_hooks(state)
        &&& retained(log)==if owners.0.len()==0 {Seq::empty()} else {seq![owners.0@]}
    }),
    decreases words.len(),
{
    let log=command_words::settings(a,state,owners,words);
    if words.len()==0 {
        let start=Seq::empty();
        extend::<F>(p,start,Setting::Arg0(a));
        extend::<F>(p,start.push(Setting::Arg0(a)),Setting::Restore(state));
        extend::<F>(p,start.push(Setting::Arg0(a)).push(Setting::Restore(state)),Setting::Inherit(owners));
        assert(caller_hooks(state) =~= if caller::restore_needed(state) {seq![state]} else {Seq::empty()});
        assert(log =~= start.push(Setting::Arg0(a)).push(Setting::Restore(state)).push(Setting::Inherit(owners)));
    } else {
        let prior=words.drop_last();
        let word=words.last();
        recipe(p,a,state,owners,prior);
        let earlier=command_words::settings(a,state,owners,prior);
        extend(p,earlier,Setting::Arg(word));
        broadcast use Seq::lemma_push_map_commute;
        assert(words =~= prior.push(word));
        assert(log =~= earlier.push(Setting::Arg(word)));
        if rejected(p,a,words) && nul_free(p) && nul_free(a) {
            let i=choose|i:int| 0<=i<words.len() && !nul_free(#[trigger] words[i]);
            if i<prior.len() { assert(prior[i]==words[i]); }
        }
        if rejected(p,a,prior) && nul_free(p) && nul_free(a) {
            let i=choose|i:int| 0<=i<prior.len() && !nul_free(#[trigger] prior[i]);
            assert(words[i]==prior[i]);
        }
        if !nul_free(word) { assert(words[words.len()-1]==word); }
    }
}

// The static shim supplies InputFiles::default(). Use the same Image
// implementation and argument iterator as public Tool commands.
pub(crate) fn prepare(program:&[u8],first:&[u8],state:CallerState,tail:&[Vec<u8>]) -> (command:Command)
    requires nul_free(program@), nul_free(first@),
        forall|i:int| 0<=i<tail.len() ==> nul_free((#[trigger] tail@[i])@),
    ensures command.program()==program@, command.inherits(), kernel_words(&command,first@,tail@),
        command.hooks()==caller_hooks(state),
{
    let inputs=Owners(Vec::new());
    let image=command_words::command_slice::<Physical<crate::native_pipes::Lease>>(program,first,state,&inputs,tail);
    proof {
        let words=tail@.map_values(|w:Vec<u8>| w@);
        image.identifies(first@,state,inputs,words);
        assert(image.captured().len()==0);
        assert(!rejected(program@,first@,words));
        let slots=image.unix.argv();
        assert(image.faithful());
        assert(image.output().arguments.len()==words.len());
        assert(slots.len()==tail.len()+2);
        assert(slots[0] matches Some(word) && word@==first@);
        assert forall|i:int| 0<=i<tail.len() implies
            ((#[trigger] slots[i+1]) matches Some(word) && word@==tail@[i]@) by {
            assert(image.output().arguments[i]==native_word(words[i]));
            assert(slots.drop_last().skip(1)[i]==slots.drop_last()[i+1]);
            assert(slots.drop_last()[i+1]==slots[i+1]);
        }
    }
    image.unix
}

pub(crate) struct Observed<'a> {
    pub(crate) program: &'a [u8],
    pub(crate) arguments: std::slice::Iter<'a,Option<Vec<u8>>>,
    pub(crate) error: Option<&'static str>,
    pub(crate) spawn_error: Option<&'static str>,
}

#[cfg(pinned_response)]
impl Physical<crate::native_pipes::Lease> {
    pub(crate) fn into_native(self, identity:Ghost<int>) -> (r:crate::native_pipes::Command)
        requires self.materialized(), self.restoration().len() <= 1, self.captured().len() <= 1,
        ensures r.identity@ == identity@, r.captures() == self.captured(),
            r.line.readable(), r.line.program() == self.output().program,
            r.line.argv() == seq![self.output().argv0] + self.output().arguments,
            r.saw_nul == (self.output().error is Some),
            r.tool_caller(if self.restoration().len() == 1 {Some(self.restoration()[0])} else {None}),
            crate::supervised_command::environment(&r.env,None), r.pgroup is None && r.cwd is None,
            r.credentials.uid is None && r.credentials.gid is None,
            r.stdin is None && r.stdout is None && r.stderr is None,
    {
        let Physical { unix,owners,.. } = self;
        let Command { line,saw_nul,mut closures,.. } = unix;
        let Captures(mut staged) = owners;
        let ghost output = self.output();
        let ghost old_hooks = staged@;
        proof {
            assert(staged.len() == self.captured().len());
            let all = line.argv();
            assert(all =~= seq![output.argv0] + output.arguments) by {
                assert(all.len() == output.arguments.len()+1);
                assert(all[0] == output.argv0);
                assert forall|i:int| 0 <= i < output.arguments.len() implies
                    #[trigger] all[i+1] == output.arguments[i] by {}
            };
        }
        let restore = if closures.is_empty() { None } else { closures.pop() };
        let hook = if staged.is_empty() { None } else { staged.pop() };
        assert(self.captured() =~= match hook {
            Some(hook) => seq![hook.owners()],
            None => Seq::empty(),
        }) by {
            if hook is Some {
                assert(old_hooks.len() == 1 && old_hooks[0] == hook->Some_0);
            }
        };
        crate::native_pipes::Command::from_tool(line,saw_nul,restore,hook,identity)
    }
}

pub(crate) struct Receipt {
    pub(crate) program:Seq<u8>,
    pub(crate) argv0:Seq<u8>,
    pub(crate) arguments:Seq<Seq<u8>>,
    pub(crate) error: Option<Seq<char>>,
}

pub(crate) open spec fn expected(p:Seq<u8>,first:Seq<u8>,words:Seq<Seq<u8>>)->Receipt {
    Receipt{program:native_word(p),argv0:native_word(first),arguments:words.map_values(|w:Seq<u8>|native_word(w)),
        error:if rejected(p,first,words) {Some("nul byte found in provided data"@)} else {None}}
}

impl<F:OpenFile> Physical<F> {
    pub(crate) closed spec fn captured(&self)->Seq<Seq<Arc<F>>> { self.owners.captures() }
    pub(crate) closed spec fn restoration(&self)->Seq<CallerState> { self.unix.hooks() }
    pub(crate) closed spec fn output(&self)->Receipt {
        let slots=self.unix.argv();
        Receipt{program:self.unix.program(),argv0:slots[0].unwrap()@,
            arguments:slots.drop_last().skip(1).map_values(|p:Option<Vec<u8>>|p.unwrap()@),
            error:if self.unix.saw_nul {Some("nul byte found in provided data"@)} else {None}}
    }

    pub(crate) proof fn identifies(&self,first:Seq<u8>,state:CallerState,owners:Owners<Arc<F>>,words:Seq<Seq<u8>>)
        requires self.materialized(),self.settings()==command_words::settings(first,state,owners,words),
        ensures self.output()==expected(self.program(),first,words), self.restoration()==caller_hooks(state),
            self.captured()==if owners.0.len()==0 {Seq::empty()} else {seq![owners.0@]},
    {
        recipe(self.program(),first,state,owners,words);
        let slots=self.unix.argv();
        let tail=slots.drop_last().skip(1);
        let log=self.log@;
        assert(self.faithful());
        assert(log==command_words::settings(first,state,owners,words));
        assert(arguments(log)==words.map_values(|w:Seq<u8>|native_word(w)));
        assert(arguments(log).len()==words.len());
        assert forall|i:int| 0<=i<words.len() implies
            (#[trigger] tail[i]).unwrap()@==native_word(words[i]) by {
            assert(slots[1+i] matches Some(v) && v@==arguments(log)[i]);
            assert(words.map_values(|w:Seq<u8>|native_word(w))[i]==native_word(words[i]));
            assert(tail[i]==slots.drop_last()[i+1]);
            assert(tail[i]==slots[i+1]);
        }
        assert(self.output().arguments =~= words.map_values(|w:Seq<u8>|native_word(w)));
    }

    pub(crate) fn inspect(&self)->(o:Observed<'_>)
        requires self.materialized(),
        ensures o.program@==self.output().program, o.arguments.remaining().len()==self.output().arguments.len(),
            forall|i:int| 0<=i<o.arguments.remaining().len() ==> (
                *#[trigger] o.arguments.remaining()[i] matches Some(w) && w@==self.output().arguments[i]),
            (match o.error {Some(m)=>Some(m@),None=>None})==self.output().error,
            (match o.spawn_error {Some(m)=>Some(m@),None=>None})==self.output().error,
    {
        let program=self.unix.get_program();
        let args=self.unix.get_args();
        let error=match self.unix.exec_setup(Stdio::Inherit) {
            Err(SetupError::InvalidInput(message))=>Some(message),
            Ok(_)=>None,
        };
        proof {
            let slots=self.unix.argv();
            let remaining=args.remaining();
            let tail=slots.drop_last().skip(1);
            assert(remaining.len()+2==slots.len());
            assert forall|i:int| 0<=i<remaining.len() implies
                ((*#[trigger] remaining[i]) matches Some(v) && v@==self.output().arguments[i]) by {
                assert(remaining.map_values(|v:&Option<Vec<u8>>|*v)[i] == *remaining[i]);
                assert(tail[i]==slots.drop_last()[i+1]);
                assert(slots[i+1] is Some);
            }
        }
        let spawn_error=match self.unix.spawn_guard() {
            Some(SetupError::InvalidInput(message))=>Some(message),None=>None,
        };
        Observed{program,arguments:args,error,spawn_error}
    }
}
}
