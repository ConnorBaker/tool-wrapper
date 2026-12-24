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
    ensures walked(args@,syntax,limits,edit,storage,final(actual)@,r),
))]
pub fn walk<
    S: Syntax,
    F: FnMut(S::Word<'_>) -> io::Result<Edit>,
    #[cfg(verus_keep_ghost)] K: Inputs,
>(
    args: &[Argument],
    syntax: S,
    limits: Limits,
    edit: F,
    #[cfg(verus_keep_ghost)] storage: K,
    #[cfg(verus_keep_ghost)] actual: &mut Ghost<(Walker<S, F, K>, WalkEnd<K>)>,
) -> Result<ControlFlow<(), Option<PreparedArgs>>, Cause> {
    let depth = limits.depth;
    let mut walker = Walker {
        syntax,
        remaining: limits.bytes,
        files: InputFiles::default(),
        editor: edit,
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
    let frame = Frame {
        args: Args::Borrowed(args),
        source: None,
        #[cfg(verus_keep_ghost)]
        entry: verus_exec_expr!(Ghost(Context { at:Seq::empty(), source:None, words:word_bytes(args@) })),
    };
    proof! {
        reveal(replies);
        assert(walker.log() =~= Seq::empty());
        assert(walker.ready()) by { reveal(retained); }
    }
    let traversal = walker.words(frame, depth);
    proof_decl! { let ghost after = walker; }
    #[cfg(verus_keep_ghost)]
    let mut end = verus_exec_expr!(Ghost(actual@.1));
    let (revised_args, stopped) = match traversal {
        Ok(args) => (args, None),
        Err(failure) => (None, Some(failure)),
    };
    let prepared = walker.finish(
        revised_args,
        #[cfg(verus_keep_ghost)]
        &mut end,
    );
    let output = match stopped {
        None => Ok(ControlFlow::Continue(prepared)),
        Some(Failure::Stopped) => Ok(ControlFlow::Break(())),
        Some(Failure::Error(error)) => Err(error),
    };
    proof! {
        let ghost output = output;
        *actual = Ghost((after,end@));
        assert(after.log().skip(0) =~= after.log());
        assert(after.returned(depth as nat,output));
        let keep = output matches Ok(ControlFlow::Continue(Some(_)));
        assert forall|reg:Registration| #[trigger] after.log().contains(Reply::Stage(reg)) implies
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
                native_visits::<S>(word_bytes(args@),depth as nat,after.log(),output,files);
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
                    native_rewrite::<S>(word_bytes(args@),depth as nat,after.log(),output,files);
                }
            }
        }
    }
    output
}

// The production walker and the native proof use the same operands. The
// observer records grammar calls, storage effects and the editor's replies.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(super) struct Walker<S: Syntax, F, #[cfg(verus_keep_ghost)] K: Inputs> {
    syntax: S,
    remaining: usize,
    files: InputFiles,
    editor: F,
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
    #[cfg(verus_keep_ghost)] K: Inputs,
> walker!()
{
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).ready(), index < Frame::words(frame).len(),
            Frame::path(frame) == frame.entry@.source,
            index < frame.entry@.words.len(),
            Frame::words(frame).skip(index as int) == frame.entry@.words.skip(index as int),
        ensures final(self).observed(old(self),r),
            final(self).left() == old(self).left(),
            final(self).log() == old(self).log().push(replay::group_reply(frame.entry@,index as int,r)),
            S::gnu() ==> obs::gnu_reply(final(self).log().last()),
            r matches Ok((next, group)) ==> index < next <= Frame::words(frame).len() && next == index + group.words,
            r matches Ok((_,Group { kind:Kind::Word(word), .. })) ==> final(self).chosen(frame,word),
    ))]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    pub(super) fn group<'w>(
        &mut self,
        frame: &'w Frame<'_>,
        index: usize,
    ) -> Result<(usize, Group<'w, S::Word<'w>>), Failure> {
        let words = replay::args_slice(&frame.args);
        let source = frame.source;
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
            let ghost action = Action::<K,S>::Group(classified,frame.entry@,index as int);
            let ghost reply = action.reply();
            proof {
                assert(tail@ =~= frame.args@.skip(index as int));
                assert(word_bytes(tail@) =~= word_bytes(frame.args@).skip(index as int));
                assert(grouped(&self.syntax,frame.entry@,index as int,classified));
                if S::gnu() {
                    let input = frame.entry@.words;
                    let i = index as int;
                    assert(input.skip(i)[0] == word_bytes(frame.args@).skip(i)[0]);
                    assert(tail@[0] == frame.args@[i]);
                }
            }
            self.reader.storage.after_grammar(&self.syntax,&self.files,
                Ghost(old(self).log()),Ghost(reply),Ghost(true));
            self.record(Ghost(action),Ghost(*old(self)));
        });
        Ok(classified?)
    }

    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    #[cfg_attr(verus_keep_ghost, verifier::rlimit(50))]
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).ready(),
            old(self).chosen(frame,word),
            old(self).log().last() matches Reply::Group(at,i,Some((_,p,Shape::Word)))
                && at == frame.entry@ && p == before_word@,
            Frame::path(frame) == frame.entry@.source,
        ensures {
            let reply = final(self).log().last();
            let replacement = reply->Word_2.replacement;
            &&& final(self).observed(old(self),r)
            &&& final(self).log() == old(self).log().push(reply)
            &&& reply matches Reply::Word(at,i,call) && at == frame.entry@
                && i == old(self).log().last()->Group_1 && call.word == S::observed(&word)
            &&& final(self).left() == old(self).left()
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
        word: S::Word<'_>,
        before_word: &[u8],
    ) -> Result<Option<Vec<u8>>, Failure> {
        proof_decl! { let ghost invoked_word = word; let ghost index = self.log().last()->Group_1; }
        let source = frame.source;
        let decision = crate::invoke::one(&mut self.editor, word);
        #[cfg(verus_keep_ghost)]
        verus_exec_expr!(self.reader.storage.after_editor(Ghost(old(self).log()), Ghost(self.files.0@),
            Ghost(replay::transferred(decision)),
        ));
        proof_decl! {
            let ghost mid = self.reader.storage;
            let ghost decision_snapshot = decision;
            let ghost proposal: Result<Option<Vec<u8>>,Failure> = replay::project_proposal(decision_snapshot);
            let ghost reply = replay::word_reply(frame.entry@,index,S::observed(&invoked_word),proposal);
            let ghost log = self.log().push(reply);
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
                    assert(replay::replacement(log)==Some((spelling(frame.source),word)));
                    assert(review matches Some(answer) && verdict(&self.syntax,spelling(source),word,answer));
                }
            }
            self.reader.storage.after_validation(&self.syntax,&self.files,Ghost(log),Ghost(report));
            proof {
                native_commit::retain(&old(self).reader.storage,&mid,&self.reader.storage);
                assert(callback::called(old(self).editor,self.editor,invoked_word,decision_snapshot));
            }
            let ghost action = Action::Edit(mid,decision_snapshot,review,(frame.entry@,index,invoked_word));
            assert(halt(action) == match output { Ok(_) => None, Err(error) => Some(error) });
            self.record(Ghost(action),Ghost(*old(self)));
        });
        output
    }

    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).ready(),
            paths::request(old(self).log(),S::FILE_RELATIVE) matches Some((_,p)) && p==path@,
        ensures final(self).observed(old(self),r),
            final(self).left() <= old(self).left(), {
                let at = paths::child(old(self).log(),S::FILE_RELATIVE);
                let data = final(self).log().last()->Read_2;
                &&& final(self).log() == old(self).log().push(Reply::Read(at,path@,data))
                &&& match r {
                    Err(_) => data is None,
                    Ok((source,args)) => data matches Some(input) && source@ == input.source
                        && crate::load::child_input(input,S::FILE_RELATIVE,path@,input.source,word_bytes(args@),
                            old(self).left(), final(self).left()),
                }
            },
    ))]
    pub(super) fn load(&mut self, path: &[u8]) -> Result<(Vec<u8>, Vec<Vec<u8>>), Failure> {
        #[cfg(verus_keep_ghost)]
        self.reader.begin();
        #[cfg(verus_keep_ghost)]
        let at = verus_exec_expr!(Ghost(paths::child(self.log(), S::FILE_RELATIVE)));
        #[cfg(verus_keep_ghost)]
        let mut receipt = verus_exec_expr!(Ghost(load::Receipt::empty()));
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
                finish_read(&self.syntax,end,path@,log,old(self).left(),self.remaining,load::projected(loaded));
                if S::gnu() {
                    let returned = loaded;
                    if let Ok((_,words)) = returned {
                        let data = log.parser->Prepare_0;
                        assert(lexer::decoded(data.contents,data.decoded));
                        lexer::decoded_tokens(data.contents,data.decoded);
                        assert(word_bytes(words@) == lexer::tokens(data.contents));
                    }
                }
            }
            let ghost action = Action::<K,S>::Read(end,log,loaded,at@,path@);
            let ghost reply = action.reply();
            self.reader.storage.after_grammar(&self.syntax,&self.files,
                Ghost(old(self).log()),Ghost(reply),Ghost(log.bytes() is Some));
            proof {
                native_commit::retain(&old(self).reader.storage,&end.actor(),&self.reader.storage);
                reveal(crate::paths::follows);
            }
            self.record(Ghost(action),Ghost(*old(self)));
        });
        Ok(loaded?)
    }

    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    #[cfg_attr(verus_keep_ghost, verifier::rlimit(35))]
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).ready(), crate::installed_open::label(label) == S::label(),
            revised is Some ==> obs::edited(old(self).log()),
        ensures final(self).observed(old(self),r),
            final(self).log() == old(self).log().push(final(self).log().last()),
            final(self).left() == old(self).left(),
            match (revised,r) {
                (None,Ok(None)) => final(self).log().last() == Reply::Reuse(site@.0),
                (Some(words),Ok(Some(name))) => {
                    &&& final(self).log().last() matches Reply::Stage(reg)
                    &&& reg.address == site@.0 && reg.depth == site@.1
                    &&& reg.image.path == name@ && reg.image.words == word_bytes(words@)
                    &&& name.len() > 0
                },
                (Some(words),Err(_)) => final(self).log().last() == Reply::FailedStage(site@.0,site@.1,word_bytes(words@),path@),
                _ => false,
            },
    ))]
    pub(super) fn finish_child(
        &mut self,
        path: Vec<u8>,
        revised: Option<Vec<Vec<u8>>>,
        label: &CStr,
        #[cfg(verus_keep_ghost)] site: Ghost<(Address, nat)>,
    ) -> Result<Option<Vec<u8>>, Failure> {
        let Some(args) = revised else {
            #[cfg(verus_keep_ghost)]
            verus_exec_expr!(self.record(Ghost(Action::Reuse(site@.0)),Ghost(*old(self))));
            return Ok(None);
        };
        let syntax = &self.syntax;
        let image = staged::accepted_image(
            args.as_slice(),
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
            let checked = Ghost(if let Err(i) = image { i as nat + 1 } else { args@.len() });
            self.reader.storage.after_image(syntax,&self.files,prior,checked,&image);
        });
        proof_decl! { let ghost ready = self.reader.storage; let ghost encoded = image; }
        let stored = match image {
            Ok(bytes) => match self.files.stage(
                #[cfg(verus_keep_ghost)]
                &mut self.reader.storage,
                label,
                bytes.as_slice(),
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
            let ghost words = word_bytes(args@);
            let ghost receipt = match raw {
                Ok(path) => {
                    let owner = self.files.0@.last();
                    let image = model::Image { path:path@, words, slot:owner.slot(), description:owner.description(), bytes:encoded->Ok_0@ };
                    Ok(Registration { address:site@.0, depth:site@.1, owner:old(self).files.0@.len() as int, image })
                },
                Err(error) => Err((site@.0,site@.1,words,error)),
            };
            proof {
                native_commit::retain(&old(self).reader.storage,&ready,&self.reader.storage);
                assert(stored_file(syntax,&old(self).reader.storage,old(self).log(),&ready,&self.reader.storage,
                    old(self).files.0@,self.files.0@,receipt));
            }
            let ghost action = Action::<K,S>::Stage(ready,receipt);
            self.record(Ghost(action),Ghost(*old(self)));
        });
        Ok(Some(staged?))
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).ready(), cursor <= input.len(),
            Frame::path(frame) == frame.entry@.source,
            S::gnu() ==> obs::gnu_operand(Operand { context:frame.entry@, bytes:input@, sep:separator },group@),
        ensures final(self).observed(old(self),r),
            final(self).left() == old(self).left(),
            final(self).log() == old(self).log().push(Reply::Field(
                Operand { context:frame.entry@, bytes:input@, sep:separator },group@,cursor as int,match r { Ok(f) => Ok(f), Err(_) => Err(()) })),
    ))]
    pub(super) fn next_file(
        &mut self,
        frame: &Frame<'_>,
        #[cfg(verus_keep_ghost)] group: Ghost<int>,
        input: &[u8],
        separator: Option<u8>,
        cursor: usize,
    ) -> Result<Option<IncludeField>, Failure> {
        let answer = self.syntax.next_file(input, separator, cursor);
        proof_decl! { let ghost observed = answer; }
        let field = match answer {
            Ok(value) => Ok(value),
            Err(error) => Err(contextual(frame.source, GrammarError::Field(error))),
        };
        #[cfg(verus_keep_ghost)]
        verus_exec_expr!({
            let ghost operand = Operand { context:frame.entry@, bytes:input@, sep:separator };
            proof { reveal(obs::gnu_operand); }
            assert(scanned(&self.syntax,operand,cursor as int,observed));
            let ghost action = Action::<K,S>::Scan(operand,group@,cursor as int,field);
            let ghost reply = action.reply();
            self.reader.storage.after_grammar(&self.syntax,&self.files,
                Ghost(old(self).log()),Ghost(reply),Ghost(true));
            self.record(Ghost(action),Ghost(*old(self)));
        });
        Ok(field?)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).ready(),
            old(self).log().len()>0, {
                let child = old(self).log().last().key().0;
                &&& child.len()>0 && old(self).log().last().key().1 is Return
                &&& S::gnu() ==> separator is None
            },
            !S::FILE_RELATIVE ==> path.len() > 0,
        ensures final(self).observed::<()>(old(self),Ok(())), final(self).left() == old(self).left(),
            final(self).log() == old(self).log().push(Reply::Encode(
                old(self).log().last().key().0,path@,replay::path_word(r),separator)),
    ))]
    pub(super) fn encode_file(&mut self, path: Vec<u8>, separator: Option<u8>) -> Option<Vec<u8>> {
        proof_decl! { let ghost operand = path@; }
        let r = self.syntax.encode_file(path, separator);
        #[cfg(verus_keep_ghost)]
        verus_exec_expr!({
            let ghost child = self.log().last().key().0;
            proof {
                S::gnu_base();
            }
            let ghost action = Action::<K,S>::Encode(child,operand,replay::path_word(r),separator);
            let ghost reply = action.reply();
            self.reader.storage.after_grammar(&self.syntax,&self.files,
                Ghost(old(self).log()),Ghost(reply),Ghost(true));
            self.record(Ghost(action),Ghost(*old(self)));
        });
        r
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(e =>
        requires old(self).ready(),
            replay::structural(old(self).log(),old(self).origin().root,
                S::FILE_RELATIVE,spelling(path),reason),
        ensures final(self).observed::<()>(old(self),Err(e)), final(self).left() == old(self).left(),
            final(self).log() == old(self).log(),
    ))]
    pub(super) fn reject(&mut self, path: Option<&[u8]>, reason: GrammarError) -> Failure {
        let source = contextual(path, reason);
        proof! {
            let log=self.log();
            if S::gnu() {
                S::gnu_base();
                reveal(obs::gnu_operand);
            }
            self.rejection = Ghost(Some(source));
        }
        source.into()
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires self.certified(),
        ensures S::gnu() ==> obs::gnu_profile(self.log()),
            self.ready() ==> obs::admissible(self.log(),|word:Seq<u8>| S::ordinary(word)),
            obs::encoded_stages(self.log(),S::encoding()),
            self.holds_stages(), self.finished(args is Some,final(end)@),
            match args {
                Some(words) => r matches Some(p) && p.args==words && p.inputs.0@==self.files.0@,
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
