//! Walk argv and each included file in depth-first order.
use super::issue::GrammarError;
#[cfg(not(verus_keep_ghost))]
use super::{Group, Kind, Syntax, Walker, load, replay};
use crate::byte_edits::ByteEdits;
#[cfg(verus_keep_ghost)]
use crate::{
    chronology::{self as order, End, Work},
    load,
    model::{Address, Operand, Words},
    observations::{self as obs, History, Reply, Shape},
    option::{Group, Kind},
    paths, replay,
    response_walker::{Inputs, Syntax, Walker},
};
use replay::{Args, Failure, Frame};
use std::io;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

// One decision per file. A replacement forces relocation even when the bytes agree.
// Rebasing an unchanged child only matters if this file is relocated.
pub(super) struct Changes {
    pub(super) edited: bool,
    pub(super) missed: bool,
}

impl<
    S: Syntax,
    F: FnMut(S::Word<'_>) -> io::Result<replay::Edit>,
    #[cfg(verus_keep_ghost)] K: Inputs,
> walker!()
{
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).ready(),
            obs::keys(old(self).log()).no_duplicates(),
            S::FILE_RELATIVE ==> (Frame::path(&initial) matches Some(path) ==> load::absolute_path(path)),
            obs::fresh(old(self).log(),obs::group_suffix(Frame::address(&initial),0)),
            initial.entry@.words == Frame::words(&initial),
            Frame::path(&initial) == initial.entry@.source,
            replay::entered(old(self).log(),old(self).origin().root,initial.entry@,old(self).log().len() as int),
        ensures {
            let log = final(self).log();
            let body = log.skip(old(self).log().len() as int);
            let here = replay::occurrence::<S>(&initial,depth as nat);
            &&& final(self).observed(old(self),r)
            &&& obs::keys(log).no_duplicates()
            &&& obs::grows(old(self).log(),log,obs::group_suffix(here.context.at,0))
            &&& match r {
                Err(_) => order::walk_prefix(body,here,End::Cut),
                Ok(revised) => order::replayed(body,here,match revised {
                    Some(words) => Some(crate::quoting::word_bytes(words@)), None => None,
                }),
            }
        },
        decreases depth, 2int,
    ))]
    #[cfg_attr(verus_keep_ghost, verifier::rlimit(80))]
    pub(super) fn words(
        &mut self,
        initial: Frame<'_>,
        depth: u8,
    ) -> Result<Option<Vec<Vec<u8>>>, Failure> {
        let mut frame = initial;
        proof_decl! {
            let ghost at = Frame::address(&frame);
            let ghost region = obs::group_suffix(at,0);
            let ghost original = Frame::words(&frame);
            let ghost work = Work::Frame;
            let ghost first=self.log();
            let ghost base=first.len() as int;
            let ghost here=replay::occurrence::<S>(&frame,depth as nat);
        }
        let len = replay::args_slice(&frame.args).len();
        let mut index = 0;
        let mut changes = Changes {
            edited: false,
            missed: false,
        };
        proof! {
            assert(self.log().skip(base) =~= Seq::<Reply>::empty());
            obs::no_edits();
            assert(order::segment(Seq::<Reply>::empty(),here,work,End::At(0,original,false))) by {
                reveal(order::segment);
            }
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                old(self).ready(), at == Frame::address(&initial), original == Frame::words(&initial),
                len == original.len(), work == Work::Frame, region == obs::group_suffix(at,0),
                first == old(self).log(), base == first.len(),
                here == replay::occurrence::<S>(&initial,depth as nat),
                self.origin() == old(self).origin(),
                self.left() <= old(self).left(), self.ready(),
                Frame::address(&frame) == at, Frame::words(&frame).len() == len,
                index <= len,
                Frame::path(&frame) == Frame::path(&initial),
                index>0 ==> replay::group_end(self.log(),at),
                changes.edited ==> index > 0 && frame.args is Owned,
                changes.edited == obs::edited(self.log().skip(base)),
                obs::keys(self.log()).no_duplicates(),
                S::FILE_RELATIVE ==> (Frame::path(&frame) matches Some(path) ==> load::absolute_path(path)),
                here == replay::occurrence::<S>(&frame,depth as nat),
                order::segment(self.log().skip(base),here,work,End::At(index as int,Frame::words(&frame),changes.missed)),
                obs::grows(old(self).log(),self.log(),region),
                obs::fresh(self.log(),obs::group_suffix(at,index as int)),
                Frame::words(&frame).skip(index as int) == original.skip(index as int),
                !S::FILE_RELATIVE && !changes.edited ==> Frame::words(&frame)==original,
                changes.missed ==> S::FILE_RELATIVE,
                frame.entry@ == initial.entry@,
                frame.entry@.words == original,
                Frame::path(&frame) == frame.entry@.source,
                replay::entered(first,self.origin().root,frame.entry@,base),
            decreases len-index,
        ))]
        while index < len {
            proof_decl! {
                let ghost start = index as int;
                let ghost before_words = Frame::words(&frame);
                let ghost progress_at = End::At(start,before_words,changes.missed);
                let ghost prior = self.log();
                let ghost group_key = (at,obs::Site::Group(start));
                let ghost word_key = (at,obs::Site::Word(start));
            }
            proof! {
                assert(Frame::words(&frame).skip(start)[0] == original.skip(start)[0]);
                assert(Frame::words(&frame)[start] == original[start]);
            }
            let (next, replacement) = {
                let grouped = self.group(&frame, index);
                proof_decl! {
                    let ghost begun = self.log();
                    let ghost entry = self.log().last();
                }
                proof! {
                    obs::appended(prior,begun,group_key);
                    if grouped is Err {
                        order::step_suffix(prior,begun,begun,base);
                        order::append(first,prior,begun,here,work,progress_at,End::Cut);
                    }
                }
                let (next, Group { prefix, kind, .. }) = grouped?;
                let replacement = match kind {
                    Kind::Word(word) => {
                        let checked = self.edit(&frame, word, prefix);
                        proof! {
                            let progress = self.log();
                            obs::appended(begun,progress,word_key);
                            let body = progress.skip(begun.len() as int);
                            assert(body =~= seq![progress.last()]);
                            obs::edited_reply(progress.last());
                            order::step_suffix(prior,begun,progress,base);
                            if checked is Err {
                                order::append(first,prior,progress,here,work,progress_at,End::Cut);
                            }
                        }
                        let replacement = checked?;
                        changes.edited |= replacement.is_some();
                        replacement
                    }
                    Kind::Files { paths, separator } => {
                        proof! {
                            reveal(obs::gnu_operand);
                            assert(entry == Reply::Group(frame.entry@,start,Some((next as int,prefix@,Shape::Fields(paths@,separator)))));
                        }
                        let selection = self.fields(&frame, paths, separator, depth, &mut changes);
                        proof! {
                            let progress = self.log();
                            order::step_suffix(prior,begun,progress,base);
                            if selection is Err {
                                order::append(first,prior,progress,here,work,progress_at,End::Cut);
                            }
                        }
                        let selection = selection?;
                        proof! {
                            let log=self.log();
                            let edit=replay::path_word(selection);
                            assert(order::item(log.skip(prior.len() as int),here,work,progress_at,
                                order::group_result(before_words,next as int,prefix@,edit,changes.missed)));
                        }
                        selection.map(
                            #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r@==prefix@+word@,))]
                            |word: Vec<u8>| -> Vec<u8> { replay::prefixed(prefix, word) },
                        )
                    }
                };
                (next, replacement)
            };
            proof! {
                assert(obs::edited(self.log().skip(base)) == changes.edited);
            }
            index = next;
            if let Some(word) = replacement {
                replay::replace_word(&mut frame.args, index - 1, word);
            }
            proof! {
                let actual = Frame::words(&frame);
                order::append(first,prior,self.log(),here,work,progress_at,End::At(next as int,actual,changes.missed));
                assert(actual.skip(next as int) =~= original.skip(next as int)) by {
                    assert(before_words.skip(next as int) =~= before_words.skip(start).skip(next-start));
                    assert(original.skip(next as int) =~= original.skip(start).skip(next-start));
                }
            }
        }
        if changes.edited && changes.missed {
            proof! {
                let log=self.log();
                assert(log.take(base) =~= old(self).log());
                let scope=(base,depth as nat,!S::FILE_RELATIVE);
                assert(order::ledger_closed(log,scope.0,frame.entry@,scope.1,scope.2,Frame::words(&frame),true)) by {
                    reveal(order::ledger_closed);
                }
                assert(replay::invalid_frame(log,self.origin().root,frame.entry@)) by { reveal(replay::invalid_frame); }
                order::completed(log.skip(base),here,Frame::words(&frame),true);
            }
            return Err(self.reject(frame.source, GrammarError::InvalidRebase));
        }
        proof! {
            let body = self.log().skip(base);
            order::completed(body,here,Frame::words(&frame),changes.missed);
        }
        Ok(match (changes.edited, frame.args) {
            (true, Args::Owned(words)) => Some(words),
            _ => None,
        })
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(result =>
        requires old(self).ready(),
            obs::keys(old(self).log()).no_duplicates(),
            old(self).log().len()>0, old(self).log().last() is Group,
            S::gnu() ==> obs::gnu_operand(Operand { context:frame.entry@, bytes:input@, sep },old(self).log().last()->Group_1),
            Frame::path(frame) == frame.entry@.source,
            S::FILE_RELATIVE ==> (Frame::path(frame) matches Some(path) ==> load::absolute_path(path)),
            obs::fresh(old(self).log(),obs::field_suffix(Frame::address(frame),old(self).log().last()->Group_1,0)),
        ensures {
            let before=old(self).log();
            let group=before.last()->Group_1;
            let log=final(self).log();
            let here=replay::occurrence::<S>(frame,depth as nat);
            &&& final(self).observed(old(self),result)
            &&& order::segment(log.skip(before.len() as int),here,Work::Fields(group,Operand { context:frame.entry@, bytes:input@, sep },old(changes).missed),
                match result { Ok(edit) => End::Done(replay::path_word(edit),final(changes).missed), Err(_) => End::Cut })
            &&& obs::keys(final(self).log()).no_duplicates()
            &&& obs::grows(old(self).log(), final(self).log(),
                obs::field_suffix(Frame::address(frame),group,0))
            &&& result matches Ok(value) ==> {
                let log=final(self).log();
                let at=Frame::address(frame);
                &&& replay::group_end(log,at)
                &&& log.last() matches Reply::Field(address,index,_,Ok(None)) && address==(Operand { context:frame.entry@, bytes:input@, sep }) && index==group
                &&& final(changes).edited == (old(changes).edited || obs::edited(log.skip(before.len() as int)))
                &&& final(changes).missed ==> old(changes).missed || S::FILE_RELATIVE
                &&& (value is None ==> final(changes).edited == old(changes).edited)
                &&& (!S::FILE_RELATIVE && !final(changes).edited ==> value is None)
            }
        },
        decreases depth, 1int,
    ))]
    #[cfg_attr(verus_keep_ghost, verifier::rlimit(80))]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    pub(super) fn fields(
        &mut self,
        frame: &Frame<'_>,
        input: &[u8],
        sep: Option<u8>,
        depth: u8,
        changes: &mut Changes,
    ) -> Result<Option<Vec<u8>>, Failure> {
        proof_decl! {
            let ghost at = Frame::address(frame);
            let ghost initial = *self;
            let ghost group = initial.log().last()->Group_1;
            let ghost base = initial.log().len() as int;
            let ghost lane = obs::field_suffix(at,group,0);
            let ghost operand=Operand { context:frame.entry@, bytes:input@, sep };
            let ghost work=Work::Fields(group,operand,old(changes).missed);
            let ghost here=replay::occurrence::<S>(frame,depth as nat);
        }
        let mut cursor = 0;
        let mut edits = ByteEdits::new(input);
        let directory = load::base(frame.source, S::FILE_RELATIVE);
        proof! {
            reveal(obs::gnu_operand);
            assert(self.log().skip(base) =~= Seq::<Reply>::empty());
            obs::no_edits();
            assert(order::segment(self.log().skip(base),here,work,End::Scan(0,None,changes.missed))) by { reveal(order::segment); }
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                old(self).ready(), initial == *old(self), base == initial.log().len(), at == Frame::address(frame),
                operand == (Operand { context:frame.entry@, bytes:input@, sep }), work == Work::Fields(group,operand,old(changes).missed), here==replay::occurrence::<S>(frame,depth as nat),
                group==initial.log().last()->Group_1, lane == obs::field_suffix(at,group,0),
                S::gnu() ==> obs::gnu_operand(operand,group),
                S::gnu() ==> sep is None,
                Frame::path(frame)==frame.entry@.source,
                crate::response_walker::spelling(directory)==paths::directory(S::FILE_RELATIVE,Frame::path(frame)),
                self.origin() == initial.origin(),
                self.left() <= initial.left(), self.ready(),
                order::segment(self.log().skip(base),here,work,End::Scan(cursor as int,edits.pending(),changes.missed)),
                obs::keys(self.log()).no_duplicates(),
                obs::grows(initial.log(),self.log(),lane),
                obs::fresh(self.log(),obs::field_suffix(at,group,cursor as int)),
                cursor <= input.len(), edits.original() == input@, edits.cursor().unwrap_or(0) <= cursor,
                edits.cursor() is None ==> changes.edited == old(changes).edited && edits.value() == input@,
                !S::FILE_RELATIVE && !changes.edited ==> edits.cursor() is None,
                changes.edited == (old(changes).edited || obs::edited(self.log().skip(base))),
                changes.missed ==> old(changes).missed || S::FILE_RELATIVE,
            decreases input.len()-cursor,
        ))]
        loop {
            proof_decl! {
                let ghost prior = self.log();
                let ghost previous = edits.pending();
                let ghost scan_start = End::Scan(cursor as int,previous,changes.missed);
            }
            let next = self.next_file(
                frame,
                #[cfg(verus_keep_ghost)]
                verus_exec_expr!(Ghost(group)),
                input,
                sep,
                cursor,
            );
            proof! {
                let key = (at,obs::Site::Field(group,cursor as int));
                obs::appended(prior,self.log(),key);
                let log = self.log();
                let single = log.skip(prior.len() as int);
                assert(single =~= seq![log.last()]);
                let returned = next;
                if returned is Err || (returned matches Ok(Some(field)) && !field.valid(cursor as int,input@.len())) {
                    order::append(initial.log(),prior,log,here,work,scan_start,End::Cut);
                }
            }
            let Some(field) = next? else {
                proof! {
                    let log = self.log();
                    assert(log.last() == Reply::Field(operand,group,cursor as int,Ok(None)));
                    order::step_suffix(prior,log,log,base);
                    assert(log.skip(log.len() as int) =~= Seq::<Reply>::empty());
                    obs::no_edits();
                    order::append(initial.log(),prior,log,here,work,scan_start,End::Done(previous,changes.missed));
                }
                return Ok(edits.finish());
            };
            if !field.in_bounds(cursor, input.len()) {
                return Err(self.reject(frame.source, GrammarError::InvalidSpan));
            }
            let start_byte = field.span.start;
            let end_byte = field.span.end;
            proof_decl! {
                let ghost scanned = self.log();
                let ghost child_at = at.push((group,start_byte as int));
                let ghost child_region = obs::subtree(child_at);
                let ghost encode_key = (child_at,obs::Site::Encode);
            }
            let original = match &field.decoded {
                Some(path) => path.as_slice(),
                None => &input[start_byte..end_byte],
            };
            let rebased = crate::unix_path::rebase(directory, original);
            let path = match &rebased {
                Some(path) => path.as_slice(),
                None => original,
            };
            proof! {
                assert(original@ == field.filename(input@));
                assert(replay::path_word(rebased) == crate::unix_path::rebased(paths::directory(here.relative,here.context.source),original@));
            }
            proof! {
                assert(paths::request(scanned,S::FILE_RELATIVE)==Some((child_at,path@)));
                assert(obs::fresh(scanned,child_region));
            }
            // A new child path always wins. A rebase is provisional until this
            // frame has a replacement and must itself be staged.
            let decision = self.visit(path, depth);
            proof! {
                let current = self.log();
                assert(paths::child(scanned,S::FILE_RELATIVE)==child_at);
                assert(obs::grows(scanned,current,child_region));
                assert(order::child_visit(current.skip(scanned.len() as int),child_at,here.depth,here.relative,path@,
                    match decision { Ok(value) => Ok(replay::path_word(value)), Err(_) => Err(()) }));
                let body = current.skip(scanned.len() as int);
                let complete = decision is Ok;
                if body.len() > 0 { assert(child_region(current.last().key())); }
                order::step_suffix(prior,scanned,current,base);
                if !complete || (decision == Ok(None) && rebased is None) {
                    let end=if complete { End::Scan(field.next as int,previous,changes.missed) } else { End::Cut };
                    assert(order::field_tail(body,here,group,operand,field,previous,changes.missed,end)) by {
                        reveal(order::field_tail);
                        if body.len()>0 { assert(child_at.len()<=body.last().key().0.len()); }
                    }
                    order::append(initial.log(),prior,current,here,work,scan_start,end);
                }
            }
            let decision = decision?;
            cursor = field.next;
            let (decoded, staged) = match (decision, rebased) {
                (Some(path), _) => (path, true),
                (None, Some(path)) => (path, false),
                (None, None) => continue,
            };
            proof_decl! { let ghost before_encode = self.log(); let ghost path = decoded@; }
            proof! {
                assert(before_encode.last().key()==(child_at,obs::Site::Return));
                assert(order::staged_at(before_encode,child_at,path) == staged);
            }
            let encoded = self.encode_file(decoded, sep);
            proof! {
                let current = self.log();
                let value = match &encoded { Some(bytes) => Some(bytes@), None => None };
                obs::appended(before_encode,current,encode_key);
                let complete = !staged || encoded is Some;
                let updated=order::commit(previous,input@,start_byte as int,end_byte as int,value);
                let end=if complete { End::Scan(field.next as int,updated,changes.missed || encoded is None) } else { End::Cut };
                order::step_suffix(prior,scanned,current,base);
                let body = current.skip(scanned.len() as int);
                assert(body.drop_last() =~= before_encode.skip(scanned.len() as int));
                assert(body =~= body.drop_last()+seq![current.last()]);
                obs::edited_join(body.drop_last(),seq![current.last()]);
                obs::edited_reply(current.last());
                assert(order::field_tail(body,here,group,operand,field,previous,changes.missed,end)) by {
                    assert(body.drop_last().len()>0 && body.drop_last().last()==before_encode.last());
                    assert(order::staged_at(body.drop_last(),child_at,path)==staged);
                    reveal(order::field_tail);
                }
                order::append(initial.log(),prior,current,here,work,scan_start,end);
            }
            let Some(value) = encoded else {
                if staged {
                    return Err(self.reject(None, GrammarError::InvalidPath));
                }
                changes.missed = true;
                continue;
            };
            edits.replace(start_byte..end_byte, &value);
            changes.edited |= staged;
        }
    }

    // The plain-argv owner harness must establish that it never asks to traverse a path.
    #[cfg(kani)]
    pub(super) fn no_includes(
        &mut self,
        _: &Frame<'_>,
        _: &[u8],
        _: Option<u8>,
        _: u8,
        _: &mut Changes,
    ) -> Result<Option<Vec<u8>>, Failure> {
        unreachable!("the model supplies ordinary argv words")
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).ready(),
            obs::keys(old(self).log()).no_duplicates(),
            paths::request(old(self).log(),S::FILE_RELATIVE) matches Some((at,p)) &&
                p == path@ && obs::fresh(old(self).log(),obs::subtree(at)),
        ensures {
            let place = paths::child(old(self).log(),S::FILE_RELATIVE);
            &&& final(self).observed(old(self),r)
            &&& order::child_visit(final(self).log().skip(old(self).log().len() as int),
                place,depth as nat,S::FILE_RELATIVE,path@,
                match r { Ok(value) => Ok(replay::path_word(value)), Err(_) => Err(()) })
            &&& obs::keys(final(self).log()).no_duplicates()
            &&& obs::grows(old(self).log(),final(self).log(),obs::subtree(place))
            &&& r matches Ok(decision) ==> {
                let log = final(self).log();
                let child_trace = log.skip(old(self).log().len() as int);
                &&& ((decision is Some) == obs::edited(child_trace))
                &&& decision matches Some(path) ==> log.len()>0 &&
                    (log.last() matches Reply::Stage(reg) && reg.address == place && reg.image.path == path@ && path.len() > 0)
                &&& decision is None ==> log.last() == Reply::Reuse(place)
                &&& depth > 0 && child_trace.len() > 0
            }
        },
        decreases depth, 0int,
    ))]
    #[cfg_attr(verus_keep_ghost, verifier::rlimit(90))]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    fn visit(&mut self, path: &[u8], depth: u8) -> Result<Option<Vec<u8>>, Failure> {
        proof_decl! {
            let ghost at = paths::child(self.log(),S::FILE_RELATIVE);
            let ghost prior_state = self.log();
        }
        let Some(child_depth) = depth.checked_sub(1) else {
            proof! {
                let suffix = self.log().skip(prior_state.len() as int);
                assert(suffix =~= Seq::<Reply>::empty());
                assert(order::child_visit(suffix,at,depth as nat,S::FILE_RELATIVE,path@,Err(()))) by {
                    reveal(order::child_visit);
                }
            }
            return Err(self.reject(Some(path), GrammarError::Depth));
        };
        let loaded = self.load(path);
        proof_decl! { let ghost entered = self.log(); }
        proof! {
            let key = (at,obs::Site::Read);
            obs::appended(prior_state,self.log(),key);
            let suffix = self.log().skip(prior_state.len() as int);
            assert(suffix =~= seq![self.log().last()]);
            if loaded is Err {
                assert(suffix[0] == Reply::Read(at,path@,None));
                assert(order::child_visit(suffix,at,depth as nat,S::FILE_RELATIVE,path@,Err(()))) by {
                    reveal(order::child_visit);
                }
            }
        }
        let (source, args) = loaded?;
        proof_decl! { let ghost data = entered.last()->Read_2->Some_0; }
        let child = Frame {
            #[cfg(verus_keep_ghost)]
            entry: verus_exec_expr!(Ghost(crate::model::Context {
                at,
                source: Some(data.source),
                words: data.prepared
            })),
            args: Args::Owned(args),
            source: Some(source.as_slice()),
        };
        let result = self.words(child, child_depth);
        proof_decl! {
            let ghost append = self.log();
            let ghost body = append.skip(entered.len() as int);
            let ghost suffix = append.skip(prior_state.len() as int);
        }
        proof! {
            if result is Err {
                assert(suffix[0]==entered.last() && suffix.subrange(1,suffix.len() as int) =~= body);
                assert(order::child_visit(suffix,at,depth as nat,S::FILE_RELATIVE,path@,Err(()))) by {
                    reveal(order::child_visit);
                    if body.len()>0 {
                        assert(suffix.last()==append.last() && obs::group_suffix(at,0)(append.last().key()));
                    }
                }
            }
        }
        let revised = result?;
        proof! {
            if revised is Some { obs::edited_suffix(append,entered.len() as int); }
        }
        #[cfg(verus_keep_ghost)]
        let label = S::staged_name();
        #[cfg(not(verus_keep_ghost))]
        let label = S::STAGED_NAME;
        let staged = self.finish_child(
            source,
            revised,
            label,
            #[cfg(verus_keep_ghost)]
            verus_exec_expr!(Ghost((at, child_depth as nat))),
        );
        proof! {
            obs::appended(append,self.log(),(at,obs::Site::Return));
            let visit = self.log().skip(prior_state.len() as int);
            let reply = self.log().last();
            assert(visit[0]==entered.last() && visit.last()==reply);
            assert(visit.subrange(1,visit.len() as int-1) =~= body);
            let choice = match &staged { Ok(path) => Ok(replay::path_word(*path)), Err(_) => Err(()) };
            assert(order::child_visit(visit,at,depth as nat,S::FILE_RELATIVE,path@,choice)) by {
                reveal(order::child_visit);
            }
            assert(visit =~= seq![entered.last()]+body+seq![reply]);
            obs::edited_reply(entered.last());
            obs::edited_reply(reply);
            obs::edited_join(seq![entered.last()],body);
            obs::edited_join(seq![entered.last()]+body,seq![reply]);
        }
        staged
    }
}
