/// Walk effective arguments in order, staging only changed response files
/// and their ancestors. Each include is decoded and prepared before descent.
///
/// Return [`Edit::Keep`] to observe a word without changing it. A replacement
/// transfers its files before validation and keeps them live through callback
/// drop. A file-relative grammar can be asked to encode a rebased reference
/// even for an unchanged file. Only a changed file needs a valid encoding.
///
/// [`Edit::Stop`] leaves later inputs unread, discards pending changes and
/// returns `Break(())`. Completion yields `Continue(None)` if unchanged or
/// `Continue(Some(args))` with the prepared arguments and their owners.
///
/// # Errors
///
/// A failure in inspection, the callback, validation or staging keeps the
/// original error. On return from an error or stop, the walk has released
/// its input files. Other callback effects remain the caller's responsibility.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires accepts_editor::<S,F>(edit),
    ensures walked(args@,syntax,limits,edit,input,storage,final(actual)@,r),
))]
pub fn walk<
    S: Syntax,
    F: FnMut(S::Word<'_>) -> io::Result<Edit>,
    #[cfg(verus_keep_ghost)] D: Inputs<K>,
    #[cfg(verus_keep_ghost)] K: PathIo,
>(
    args: &[Argument],
    syntax: S,
    limits: Limits,
    edit: F,
    #[cfg(verus_keep_ghost)] input: D,
    #[cfg(verus_keep_ghost)] storage: K,
    #[cfg(verus_keep_ghost)] actual: &mut Ghost<(Walker<S, F, D, K>, WalkEnd<K>)>,
) -> Result<ControlFlow<(), Option<PreparedArgs>>, Cause> {
    let depth = limits.depth;
    let mut walker = Walker {
        syntax,
        remaining: limits.bytes,
        files: InputFiles::default(),
        editor: edit,
        #[cfg(verus_keep_ghost)]
        inputs: input,
        #[cfg(verus_keep_ghost)]
        start: verus_exec_expr!(Ghost((storage, limits.bytes, edit))),
        #[cfg(verus_keep_ghost)]
        reader: RegularInput::new(storage),
        #[cfg(verus_keep_ghost)]
        root: verus_exec_expr!(Ghost(word_bytes(args@))),
        #[cfg(verus_keep_ghost)]
        steps: verus_exec_expr!(Ghost(Seq::empty())),
        #[cfg(verus_keep_ghost)]
        rejection: verus_exec_expr!(Ghost(None)),
    };
    let mut frame = Frame {
        args: Args::Borrowed(args),
        source: None,
        #[cfg(verus_keep_ghost)]
        at: verus_exec_expr!(Ghost(Seq::empty())),
    };
    proof! {
        reveal(replies);
        assert(walker.log() =~= Seq::empty());
        assert(walker.progress().ready()) by { reveal(retained); }
    }
    proof_decl! { let ghost initial = walker; let ghost original = frame; }
    let traversed = walker.words(&mut frame, depth);
    proof_decl! { let ghost after = walker; let ghost revised = Frame::words(&frame); }
    #[cfg(verus_keep_ghost)]
    let mut end = verus_exec_expr!(Ghost(actual@.1));
    let revised_args = match (&traversed, frame.args) {
        (Ok(true), Args::Owned(words)) => Some(words),
        _ => None,
    };
    let prepared = walker.finish(
        revised_args,
        #[cfg(verus_keep_ghost)]
        &mut end,
    );
    let output = match traversed {
        Ok(_) => Ok(ControlFlow::Continue(prepared)),
        Err(Failure::Stopped) => Ok(ControlFlow::Break(())),
        Err(Failure::Error(error)) => Err(error),
    };
    proof! {
        let ghost output = output;
        *actual = Ghost((after,end@));
        if traversed is Ok {
            let here = replay::occurrence::<Walker<S,F,D,K>>(&original,depth as nat);
            let words = Frame::words(&original);
            assert(crate::chronology::walk_prefix(after.log().skip(0),here,words,
                crate::chronology::End::At(words.len() as int,revised)));
        }
        assert(replay::returned(&original,depth as nat,initial,after,output));
        let keep = output matches Ok(ControlFlow::Continue(Some(_)));
        assert forall|reg:Registration| #[trigger] observations::registrations(after.log()).contains(reg) implies
            delivered(after.files.0@,actual@.1,keep,reg) by {
            registered_delivery(after,actual@.1,keep,reg);
        }
        if output matches Ok(ControlFlow::Break(_)) {
            let log = after.log();
            let i = log.len()-1;
            assert(log[i] is Word);
            assert(after.steps@[i].0 matches Action::Edit(_,Ok(replay::Edit::Stop),None,..));
        }
        if built_in::<S>() {
            witness(after.log(),word_bytes(args@));
            assert forall|files:Files| #[trigger] same_contents(after.log(),files,false) implies
                visited(after.log(),word_bytes(args@),output matches Ok(ControlFlow::Continue(_)),files) by {
                native_visits(&original,depth as nat,initial,after,output,files);
            }
        }
        if !observations::edited(after.log()) {
            reveal(retained);
            assert(after.log().skip(0) =~= after.log());
        }
        if let Ok(ControlFlow::Continue(value)) = output {
            let argv = match value { Some(prepared) => word_bytes(prepared.args@), None => word_bytes(args@) };
            if built_in::<S>() {
                assert forall|files:Files| #[trigger] same_contents(after.log(),files,true)
                    implies rewritten_agrees(after.log(),depth as nat,argv,files) by {
                    native_rewrite(&original,depth as nat,initial,after,output,files);
                }
            }
        }
    }
    output
}

// The production walker and the native proof use the same operands. The
// observer records grammar calls, storage effects and the editor's replies.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(super) struct Walker<
    S: Syntax,
    F,
    #[cfg(verus_keep_ghost)] D: Inputs<K>,
    #[cfg(verus_keep_ghost)] K: PathIo,
> {
    syntax: S,
    remaining: usize,
    files: InputFiles,
    editor: F,
    #[cfg(verus_keep_ghost)]
    inputs: D,
    #[cfg(verus_keep_ghost)]
    reader: RegularInput<K>,
    #[cfg(verus_keep_ghost)]
    start: Ghost<(K, usize, F)>,
    #[cfg(verus_keep_ghost)]
    root: Ghost<Words>,
    #[cfg(verus_keep_ghost)]
    steps: Ghost<Steps<K, F, S>>,
    #[cfg(verus_keep_ghost)]
    rejection: Ghost<Option<Contextual>>,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<
    S: Syntax,
    F: FnMut(S::Word<'_>) -> io::Result<replay::Edit>,
    #[cfg(verus_keep_ghost)] D: Inputs<K>,
    #[cfg(verus_keep_ghost)] K: PathIo,
> walker!()
{
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).progress().ready(), index < Frame::words(frame).len(),
            replay::group_input(old(self).progress().history,old(self).progress().root_words,Frame::address(frame),
                index as int,Frame::words(frame).skip(index as int),Frame::path(frame)),
        ensures replay::local(old(self).progress(), final(self).progress(), r),
            final(self).progress().history == old(self).progress().history.push(replay::group_reply(Frame::address(frame),index as int,r)),
            r matches Ok((next, group)) ==> index < next <= Frame::words(frame).len() && next == index + group.words,
            r matches Ok((_,Group { kind:Kind::Word(word), .. })) ==> final(self).chosen(frame,index,word),
    ))]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    pub(super) fn group<'w>(
        &mut self,
        frame: &'w Frame<'_>,
        index: usize,
    ) -> Result<(usize, Group<'w, S::Word<'w>>), Failure> {
        let words = replay::args_slice(&frame.args);
        let source = frame.source();
        let tail = &words[index..];
        let name = match source {
            Some(bytes) => {
                let name = OsStr::from_bytes(bytes);
                proof! { crate::std_os_str::borrowed_argument(name); }
                Some(Path::new(name))
            }
            None => None,
        };
        let answer = self.syntax.next(tail, name);
        proof_decl! { let ghost observed = answer; }
        let classified = match answer {
            Err(error) => Err(contextual(source, GrammarError::Group(error))),
            Ok(group) => match index.checked_add(group.words) {
                Some(next) if group.words != 0 && next <= words.len() => Ok((next, group)),
                _ => Err(contextual(source, GrammarError::InvalidGroup)),
            },
        };
        proof! {
            assert(replay::admitted_group(index as int,words@.len(),spelling(source),observed,classified)) by {
                if let Ok(group) = observed {
                    if group.words>0 && index as int + group.words <= words.len() {
                        assert(classified matches Ok((next,actual)) && actual==group && next as int == index as int+group.words);
                    }
                }
            }
        }
        #[cfg(verus_keep_ghost)]
        verus_exec_expr!({
            let ghost action = Action::<K,S>::Group(classified,frame.at@,index as int);
            let ghost reply = action.reply();
            proof {
                assert(tail@ =~= frame.args@.skip(index as int));
                assert(word_bytes(tail@) =~= word_bytes(frame.args@).skip(index as int));
                assert(grouped(&self.syntax,self.root@,self.log(),frame.at@,index as int,classified));
                observations::preserve_source(self.log(),self.log().push(reply),self.root@,frame.at@);
                if S::gnu() {
                    let input = observations::source(self.log(),self.root@,frame.at@)->Some_0;
                    let i = index as int;
                    assert(input.skip(i)[0] == word_bytes(frame.args@).skip(i)[0]);
                    assert(tail@[0] == frame.args@[i]);
                }
            }
            self.inputs.after_grammar(&mut self.reader.storage,&self.syntax,&self.files,
                Ghost(old(self).log()),Ghost(reply),Ghost(true));
            self.record(Ghost(action),Ghost(*old(self)));
        });
        Ok(classified?)
    }

    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    #[cfg_attr(verus_keep_ghost, verifier::rlimit(50))]
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).progress().ready(),
            old(self).chosen(frame,_index,word),
            old(self).progress().history.last() matches Reply::Group(at,i,Some((_,p,Shape::Word)))
                && at == Frame::address(frame) && i == _index && p == before_word@,
            Frame::path(frame) == obs::origin(old(self).progress().history,Frame::address(frame)),
            obs::source(old(self).progress().history,old(self).progress().root_words,Frame::address(frame)) is Some,
        ensures {
            let reply = final(self).progress().history.last();
            let replacement = reply->Word_2.replacement;
            &&& replay::observed(old(self).progress(), final(self).progress(), r)
            &&& final(self).progress().history == old(self).progress().history.push(reply)
            &&& reply matches Reply::Word(at,i,call) && at == Frame::address(frame)
                && i == _index && call.word == S::observed(&word)
            &&& final(self).progress().bytes_left == old(self).progress().bytes_left
            &&& match r {
                Ok(Some(accepted)) => replacement matches Some(raw)
                    && accepted@ == before_word@ + raw,
                Ok(None) => replacement is None,
                Err(_) => true,
            }
        },
    ))]
    pub(super) fn edit(
        &mut self,
        frame: &Frame<'_>,
        _index: usize,
        word: S::Word<'_>,
        before_word: &[u8],
    ) -> Result<Option<Vec<u8>>, Failure> {
        proof_decl! { let ghost invoked_word = word; let ghost index = _index; }
        let source = frame.source();
        let decision = crate::invoke::one(&mut self.editor, word);
        #[cfg(verus_keep_ghost)]
        verus_exec_expr!(self.inputs.after_editor(
            &mut self.reader.storage, Ghost(old(self).log()), Ghost(self.files.0@),
            Ghost(replay::transferred(decision)),
        ));
        proof_decl! {
            let ghost mid = self.reader.storage;
            let ghost decision_snapshot = decision;
            let ghost proposal: Result<Option<Vec<u8>>,Failure> = replay::project_proposal(decision_snapshot);
            let ghost reply = replay::word_reply(frame.at@,index as int,S::observed(&invoked_word),proposal);
            let ghost log = self.log().push(reply);
        }
        proof! {
            observations::preserve_source(old(self).log(),log,self.root@,frame.at@);
        }
        let output = apply_edit(&self.syntax, &mut self.files, decision, before_word, source);
        #[cfg(verus_keep_ghost)]
        verus_exec_expr!({
            let ghost review = match &output {
                Ok(Some(_)) => Some(Ok(())),
                Err(Failure::Error(Cause::Grammar(error))) => Some(Err(*error)),
                _ => None,
            };
            let ghost report = match (replay::replacement(log),review) {
                (Some((_,word)),Some(answer)) => Some((word,answer)),
                _ => None,
            };
            proof {
                if let Ok(replay::Edit::Replace(value,_)) = decision_snapshot {
                    let word = before_word@ + value@;
                    assert(replay::replacement(log)==Some((replay::path_word(frame.source),word)));
                    assert(review matches Some(answer) && verdict(&self.syntax,spelling(source),word,answer));
                }
            }
            self.inputs.after_validation(&mut self.reader.storage,&self.syntax,&self.files,Ghost(log),Ghost(report));
            proof {
                native_commit::retain(&old(self).reader.storage,&mid,&self.reader.storage);
                assert(callback::called(old(self).editor,self.editor,invoked_word,decision_snapshot));
            }
            let ghost action = Action::Edit(mid,decision_snapshot,review,(frame.at@,index as int,invoked_word));
            assert(halt(action) == match output { Ok(_) => None, Err(error) => Some(error) });
            self.record(Ghost(action),Ghost(*old(self)));
        });
        output
    }

    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).progress().ready(),
            paths::request(old(self).progress().history,S::FILE_RELATIVE) ==
                Some((Frame::address(_parent).push((_group as int,_start as int)),path@)),
        ensures replay::observed(old(self).progress(), final(self).progress(), r),
            final(self).progress().bytes_left <= old(self).progress().bytes_left, {
                let at = Frame::address(_parent).push((_group as int,_start as int));
                let data = final(self).progress().history.last()->Read_2;
                &&& final(self).progress().history == old(self).progress().history.push(Reply::Read(at,path@,data))
                &&& match r {
                    Err(_) => data is None,
                    Ok(child) => Frame::address(&child) == at && (data matches Some(input)
                        && Frame::path(&child) == Some(input.source)
                        && crate::load::child_input(input,S::FILE_RELATIVE,path@,input.source,Frame::words(&child),
                            old(self).progress().bytes_left, final(self).progress().bytes_left)),
                }
            },
    ))]
    pub(super) fn load<'a>(
        &mut self,
        _parent: &Frame<'a>,
        _group: usize,
        _start: usize,
        path: &[u8],
    ) -> Result<Frame<'a>, Failure> {
        #[cfg(verus_keep_ghost)]
        self.reader.begin();
        #[cfg(verus_keep_ghost)]
        let at = verus_exec_expr!(Ghost(_parent.at@.push((_group as int,_start as int))));
        #[cfg(verus_keep_ghost)]
        let mut receipt = verus_exec_expr!(Ghost(Seq::empty()));
        let loaded = with_actor!(
            (&mut self.reader, &mut receipt),
            load::run(&self.syntax, path, &mut self.remaining)
        );
        #[cfg(verus_keep_ghost)]
        verus_exec_expr!({
            let ghost log = receipt@;
            let ghost end = self.reader;
            proof {
                S::gnu_base();
                reveal(read_data);
                let before = old(self).remaining;
                let t = start(log,load::projected(loaded));
                if S::FILE_RELATIVE && !load::absolute_path(path@) {
                    if let load::Event::Absolute(_,Ok(name),_) = event(t) {
                        finish_read(end,name,crate::trace::tail(t),before,self.remaining);
                    } else {
                        end.no_read();
                    }
                } else {
                    finish_read(end,path@,t,before,self.remaining);
                }
                if S::gnu() {
                    assert(forall|i:int| 0 <= i < log.len() ==> gnu_event(#[trigger] log[i]));
                    let returned = loaded;
                    if let Ok((_,words)) = returned {
                        let data = load::input(end.events(),log);
                        assert(event(t) == log[0]);
                        assert(gnu_event(log[0]) && gnu_event(log[1]));
                        assert(lexer::decoded(data.contents,data.decoded));
                        lexer::decoded_tokens(data.contents,data.decoded);
                        assert(word_bytes(words@) == lexer::tokens(data.contents));
                    }
                }
            }
            let ghost action = Action::<K,S>::Read(end,log,loaded,at@,path@);
            let ghost reply = action.reply();
            self.inputs.after_grammar(&mut self.reader.storage,&self.syntax,&self.files,
                Ghost(old(self).log()),Ghost(reply),Ghost(decoded(log)));
            proof {
                native_commit::retain(&old(self).reader.storage,&end.actor(),&self.reader.storage);
                reveal(crate::paths::follows);
            }
            self.record(Ghost(action),Ghost(*old(self)));
        });
        let (source, args) = loaded?;
        Ok(Frame {
            args: Args::Owned(args),
            source: Some(source),
            #[cfg(verus_keep_ghost)]
            at,
        })
    }

    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    #[cfg_attr(verus_keep_ghost, verifier::rlimit(35))]
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).progress().ready() && Frame::path(&child) is Some,
            crate::installed_open::label(label) == S::label(),
            obs::keys(old(self).progress().history).no_duplicates(),
            exists|entered:int| #[trigger] replay::staged_arguments(old(self).progress().history,entered,Frame::address(&child),
                Frame::path(&child)->Some_0,Frame::words(&child),_depth as nat,S::FILE_RELATIVE),
        ensures replay::observed(old(self).progress(), final(self).progress(), r),
            final(self).progress().history == old(self).progress().history.push(final(self).progress().history.last()),
            final(self).progress().bytes_left == old(self).progress().bytes_left,
            match r {
                Ok(path) => {
                    &&& final(self).progress().history.last() matches Reply::Stage(reg)
                    &&& reg.address == Frame::address(&child) && reg.depth == _depth
                    &&& reg.image.path == path@ && reg.image.words == Frame::words(&child)
                    &&& reg.image.slot >= 3 && crate::staged::names_slot(path@,reg.image.slot)
                },
                Err(_) => final(self).progress().history.last() == Reply::FailedStage(Frame::address(&child)),
            },
    ))]
    pub(super) fn stage(
        &mut self,
        child: Frame<'_>,
        _depth: u8,
        label: &CStr,
    ) -> Result<Vec<u8>, Failure> {
        proof_decl! {
            let ghost depth = _depth;
            let ghost entered = choose|n:int| #[trigger] replay::staged_arguments(self.log(),n,Frame::address(&child),
                Frame::path(&child)->Some_0,Frame::words(&child),depth as nat,S::FILE_RELATIVE);
        }
        let syntax = &self.syntax;
        let path = child.source.unwrap();
        let image = staged::accepted_image(
            replay::args_slice(&child.args),
            #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures syntax.accepts(word@,r),))]
            |word: &Vec<u8>| -> bool { syntax.can_encode(word.as_slice()) },
            #[cfg_attr(verus_keep_ghost, verus_spec(bytes =>
                requires forall|i:int| 0 <= i < words.len() ==> syntax.accepts(#[trigger] words@[i]@,true),
                ensures syntax.produces(word_bytes(words@),bytes@), (S::encoding())(word_bytes(words@),bytes@),
            ))]
            |words: &[Vec<u8>]| -> Vec<u8> { syntax.encode(words) },
        );
        #[cfg(verus_keep_ghost)]
        verus_exec_expr!({
            let prior = Ghost(self.log());
            let checked = Ghost(if let Err(i) = image { i as nat + 1 } else { child.args@.len() });
            self.inputs.after_image(&mut self.reader.storage,syntax,&self.files,prior,checked,&image);
        });
        proof_decl! { let ghost ready = self.reader.storage; let ghost encoded = image; }
        let stored = match image {
            Ok(bytes) => match with_actor!(
                (&mut self.reader.storage),
                staged::store(&mut self.files.0, label, bytes.as_slice())
            ) {
                Ok(path) => Ok(path),
                Err(error) => Err(StageError::Store(error)),
            },
            Err(i) => Err(StageError::Word(i)),
        };
        let staged = stored.map_err(
            #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r.path==path, r.source==source,))]
            |source: StageError| -> FileError<StageError> { load::at(path, source) },
        );
        #[cfg(verus_keep_ghost)]
        verus_exec_expr!({
            let ghost raw = staged;
            let ghost words = word_bytes(child.args@);
            let ghost receipt = match raw {
                Ok(path) => {
                    let owner = self.files.0@.last();
                    let image = model::Image { path:path@, words, slot:owner.slot(), description:owner.description(), bytes:encoded->Ok_0@ };
                    Ok(Registration { address:child.at@, depth:depth as nat, image })
                },
                Err(error) => Err((child.at@,depth as nat,words,error)),
            };
            proof {
                native_commit::retain(&old(self).reader.storage,&ready,&self.reader.storage);
                assert(stored_file(syntax,&old(self).reader.storage,old(self).log(),&ready,&self.reader.storage,
                    old(self).files.0@,self.files.0@,path@,receipt));
            }
            let ghost action = Action::<K,S>::Stage(ready,entered,receipt);
            let ghost reply = action.reply();
            proof {
                assert(transition::<K,F,S>(&self.syntax,self.root@,old(self).log(),
                    reply,old(self).point(),action,self.point())) by { reveal(replay::staged_arguments); }
                assert(0 < entered <= self.log().len() &&
                    (self.log()[entered-1] matches Reply::Read(at,_,Some(input))
                    && at==child.at@ && input.source==replay::path_word(child.source)->Some_0)) by {
                    reveal(replay::staged_arguments);
                }
                observations::lookup_observed(self.log(),entered-1);
                observations::lookup_prefix(self.log(),self.log().push(reply),(child.at@,observations::Site::Read));
            }
            self.record(Ghost(action),Ghost(*old(self)));
        });
        Ok(staged?)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).progress().ready(), cursor <= input.len(),
            Frame::path(frame) == obs::origin(old(self).progress().history,Frame::address(frame)),
            obs::source(old(self).progress().history,old(self).progress().root_words,Frame::address(frame)) is Some,
            paths::operand(old(self).progress().history,Frame::address(frame),_group as int) == Some((input@,separator)),
        ensures replay::local(old(self).progress(), final(self).progress(), r),
            final(self).progress().history == old(self).progress().history.push(Reply::Field(
                Frame::address(frame),_group as int,cursor as int,match r { Ok(f) => Ok(f), Err(_) => Err(()) })),
    ))]
    pub(super) fn next_file(
        &mut self,
        frame: &Frame<'_>,
        _group: usize,
        input: &[u8],
        separator: Option<u8>,
        cursor: usize,
    ) -> Result<Option<IncludeField>, Failure> {
        let answer = self.syntax.next_file(input, separator, cursor);
        proof_decl! { let ghost observed = answer; }
        let field = match answer {
            Ok(value) => Ok(value),
            Err(error) => Err(contextual(frame.source(), GrammarError::Field(error))),
        };
        #[cfg(verus_keep_ghost)]
        verus_exec_expr!({
            proof { if S::gnu() { gnu_operand(self.log(),self.root@,frame.at@,_group as int); } }
            assert(scanned(&self.syntax,self.log(),frame.at@,_group as int,cursor as int,observed));
            let ghost action = Action::<K,S>::Scan(frame.at@,_group as int,cursor as int,field);
            let ghost reply = action.reply();
            self.inputs.after_grammar(&mut self.reader.storage,&self.syntax,&self.files,
                Ghost(old(self).log()),Ghost(reply),Ghost(true));
            proof {
                observations::preserve_source(self.log(),self.log().push(reply),self.root@,frame.at@);
            }
            self.record(Ghost(action),Ghost(*old(self)));
        });
        Ok(field?)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).progress().ready(),
            paths::operand(old(self).progress().history,Frame::address(_frame),_group as int) matches Some((_,sep)) && sep==separator,
            !S::FILE_RELATIVE ==> path.len() > 0,
        ensures replay::local::<(),_,_>(old(self).progress(), final(self).progress(), Ok(())),
            final(self).progress().history == old(self).progress().history.push(Reply::Encode(
                Frame::address(_frame),_group as int,cursor@,path@,match r { Some(b) => Some(b@), None => None })),
    ))]
    pub(super) fn encode_file(
        &mut self,
        _frame: &Frame<'_>,
        _group: usize,
        #[cfg(verus_keep_ghost)] cursor: Ghost<int>,
        path: Vec<u8>,
        separator: Option<u8>,
    ) -> Option<Vec<u8>> {
        proof_decl! { let ghost operand = path@; }
        let r = self.syntax.encode_file(path, separator);
        #[cfg(verus_keep_ghost)]
        verus_exec_expr!({
            proof {
                S::gnu_base();
                if S::gnu() { gnu_operand(self.log(),self.root@,_frame.at@,_group as int); }
            }
            let ghost action = Action::<K,S>::Encode(_frame.at@,_group as int,cursor@,operand,replay::path_word(r));
            let ghost reply = action.reply();
            self.inputs.after_grammar(&mut self.reader.storage,&self.syntax,&self.files,
                Ghost(old(self).log()),Ghost(reply),Ghost(true));
            self.record(Ghost(action),Ghost(*old(self)));
        });
        r
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(e =>
        requires old(self).progress().ready(),
            replay::structural(old(self).progress().history,old(self).progress().root_words,
                S::FILE_RELATIVE,spelling(path),reason),
        ensures replay::local::<(),_,_>(old(self).progress(), final(self).progress(), Err(e)),
            final(self).progress().history == old(self).progress().history,
    ))]
    pub(super) fn reject(&mut self, path: Option<&[u8]>, reason: GrammarError) -> Failure {
        let source = contextual(path, reason);
        proof! {
            let log=self.log();
            let root=self.root@;
            if S::gnu() {
                S::gnu_base();
                if let Reply::Field(at,i,_,Ok(Some(field)))=log.last() {
                    if crate::paths::operand(log,at,i) is Some { gnu_operand(log,root,at,i); }
                }
                if reason is InvalidRebase {
                    let at = choose|at:Address| #[trigger] replay::invalid_frame(log,root,at) && obs::origin(log,at)==spelling(path);
                    reveal(replay::invalid_frame);
                    reveal(crate::chronology::ledger_closed);
                    assert forall|base:int| 0<=base<=log.len() implies !crate::render::missed(log,at,base) by {}
                }
            }
            self.rejection = Ghost(Some(source));
        }
        source.into()
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires self.progress().input_origin is Some,
        ensures S::gnu() ==> obs::gnu_profile(self.progress().history,self.progress().root_words),
            self.progress().ready() ==> obs::admissible(self.progress().history,|word:Seq<u8>| S::ordinary(word)),
            obs::encoded_stages(self.progress().history,S::encoding()),
            self.progress().holds_stages(), self.finished(args is Some,final(end)@),
            match args {
                Some(words) => r matches Some(p) && p.args==words && p.inputs.0@==self.progress().owners,
                None => r is None,
            },
    ))]
    fn finish(
        self,
        args: Option<Vec<Vec<u8>>>,
        #[cfg(verus_keep_ghost)] end: &mut Ghost<WalkEnd<K>>,
    ) -> Option<PreparedArgs> {
        proof! { reveal(retained); }
        #[cfg(verus_keep_ghost)]
        let (mut storage, files) = self.finish_scope();
        #[cfg(not(verus_keep_ghost))]
        let files = self.into_files();
        proof_decl! { let ghost start = storage; }
        let result = with_actor!((&mut storage), replay::finish_owners(files, args));
        proof! { *end = Ghost((start,storage)); }
        result
    }
}

// Apply a typed callback decision at its original source. A rejected spelling
// still contributes its owners to the scope that drops the callback.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures final(files).0@ == old(files).0@ + replay::transferred(decision),
        match decision {
            Ok(replay::Edit::Replace(value,_)) => {
                let raw = prefix@+value@;
                match r {
                    Ok(Some(word)) => word@ == raw && verdict(syntax,spelling(source),raw,Ok(())),
                    Err(Failure::Error(Cause::Grammar(error))) => verdict(syntax,spelling(source),raw,Err(error)),
                    _ => false,
                }
            },
            _ => r == replay::project_proposal(decision),
        },
))]
fn apply_edit<S: Syntax>(
    syntax: &S,
    files: &mut InputFiles,
    decision: io::Result<replay::Edit>,
    prefix: &[u8],
    source: Option<&[u8]>,
) -> Result<Option<Vec<u8>>, Failure> {
    match decision {
        Ok(replay::Edit::Keep) => Ok(None),
        Ok(replay::Edit::Stop) => Err(Failure::Stopped),
        Err(error) => Err(Failure::Error(Cause::Callback(error))),
        Ok(replay::Edit::Replace(value, mut inputs)) => {
            files.0.append(&mut inputs.0);
            let word = replay::prefixed(prefix, value);
            let candidate = word.as_slice();
            if !bounds::nul_free(candidate) {
                Err(contextual(source, GrammarError::Nul).into())
            } else {
                let check = syntax.validate_replacement(candidate);
                proof! { if let Ok(unit) = &check { assert(*unit == ()); } }
                match check {
                    Ok(()) => Ok(Some(word)),
                    Err(e) => Err(contextual(source, GrammarError::Replacement(e)).into()),
                }
            }
        }
    }
}
