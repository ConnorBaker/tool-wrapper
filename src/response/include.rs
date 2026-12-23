//! Walk argv and each included file in depth-first order.
use super::issue::GrammarError;
use super::paths::PathEdit;
#[cfg(not(verus_keep_ghost))]
use super::{Group, IncludeField, Kind, Syntax, Walker, load, paths, replay};
use crate::byte_edits::ByteEdits;
#[cfg(verus_keep_ghost)]
use crate::{
    bounds::IncludeField,
    chronology::{self as order, End, Work},
    load,
    model::{Address, Words},
    native_direct_output::PathIo,
    observations::{self as obs, History, Reply, Shape},
    option::{Group, Kind},
    paths, render,
    replay::{self, Traversal},
    response_walker::{Inputs, Syntax, Walker},
};
use replay::{Failure, Frame};
use std::io;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

impl<
    S: Syntax,
    F: FnMut(S::Word<'_>) -> io::Result<replay::Edit>,
    #[cfg(verus_keep_ghost)] D: Inputs<K>,
    #[cfg(verus_keep_ghost)] K: PathIo,
> walker!()
{
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).progress().ready(),
            obs::keys(old(self).progress().history).no_duplicates(),
            S::FILE_RELATIVE ==> (Frame::path(old(frame)) matches Some(path) ==> load::absolute_path(path)),
            obs::fresh(old(self).progress().history,obs::group_suffix(Frame::address(old(frame)),0)),
            obs::source(old(self).progress().history,old(self).progress().root_words,Frame::address(old(frame))) == Some(Frame::words(old(frame))),
            Frame::path(old(frame)) == obs::origin(old(self).progress().history,Frame::address(old(frame))),
        ensures {
            let at = Frame::address(old(frame));
            &&& replay::traversal_result(old(self).progress(), final(self).progress(), r)
            &&& order::walk_prefix(final(self).progress().history.skip(old(self).progress().history.len() as int),
                replay::occurrence::<Self>(old(frame),depth as nat),Frame::words(old(frame)),
                if r is Ok { End::At(Frame::words(old(frame)).len() as int,Frame::words(final(frame))) } else { End::Cut })
            &&& Frame::address(final(frame)) == at
            &&& Frame::path(final(frame)) == Frame::path(old(frame))
            &&& obs::keys(final(self).progress().history).no_duplicates()
            &&& obs::grows(old(self).progress().history,final(self).progress().history,obs::group_suffix(at,0))
            &&& r matches Ok(edited) ==> {
                let log=final(self).progress().history;
                &&& edited ==> final(frame).args is Owned
                &&& Frame::words(final(frame)).len() == Frame::words(old(frame)).len()
                &&& (!edited || !render::missed(log,at,old(self).progress().history.len() as int))
                    && ((!S::FILE_RELATIVE && !edited) ==> Frame::words(final(frame))==Frame::words(old(frame)))
                    && (edited == obs::edited(final(self).progress().history.skip(old(self).progress().history.len() as int)))
            }
        },
        decreases depth, 2int,
    ))]
    #[cfg_attr(verus_keep_ghost, verifier::rlimit(80))]
    #[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
    pub(super) fn words(&mut self, frame: &mut Frame<'_>, depth: u8) -> Result<bool, Failure> {
        proof_decl! {
            let ghost at = Frame::address(frame);
            let ghost region = obs::group_suffix(at,0);
            let ghost original = Frame::words(frame);
            let ghost work = Work::Frame(original);
            let ghost first=self.progress().history;
            let ghost base=first.len() as int;
            let ghost here=replay::occurrence::<Self>(frame,depth as nat);
        }
        let len = replay::args_slice(&frame.args).len();
        let mut index = 0;
        let mut did_edit = false;
        let mut invalid_rebase = false;
        proof! {
            assert(original.take(0) =~= Words::empty());
            assert(self.progress().history.skip(base) =~= Seq::<Reply>::empty());
            assert(order::segment(Seq::<Reply>::empty(),here,work,End::At(0,original))) by {
                reveal(order::segment);
            }
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant self.progress().input_origin == old(self).progress().input_origin,
                self.progress().bytes_left <= old(self).progress().bytes_left, self.progress().fault is None,
                Frame::address(frame) == at, Frame::words(frame).len() == len,
                index <= len,
                Frame::path(frame) == Frame::path(old(frame)),
                index>0 ==> replay::group_end(self.progress().history,at),
                did_edit ==> index > 0 && frame.args is Owned,
                did_edit == obs::edited(self.progress().history.skip(base)),
                obs::keys(self.progress().history).no_duplicates(),
                S::FILE_RELATIVE ==> (Frame::path(frame) matches Some(path) ==> load::absolute_path(path)),
                here == replay::occurrence::<Self>(frame,depth as nat),
                order::segment(self.progress().history.skip(base),here,work,End::At(index as int,Frame::words(frame))),
                obs::grows(old(self).progress().history,self.progress().history,region),
                obs::fresh(self.progress().history,obs::group_suffix(at,index as int)),
                Frame::words(frame).skip(index as int) == original.skip(index as int),
                !S::FILE_RELATIVE && !did_edit ==> Frame::words(frame)==original,
                render::missed(self.progress().history,at,base) == invalid_rebase,
                self.progress().root_words == old(self).progress().root_words,
                obs::source(self.progress().history,self.progress().root_words,at) == Some(original),
                Frame::path(frame) == obs::origin(self.progress().history,at),
            decreases len-index,
        ))]
        while index < len {
            proof_decl! {
                let ghost start = index as int;
                let ghost before_words = Frame::words(frame);
                let ghost progress_at = End::At(start,before_words);
                let ghost prior = self.progress().history;
                let ghost untouched = obs::group_suffix(at,start);
                let ghost group_key = (at,obs::Site::Group(start));
                let ghost word_key = (at,obs::Site::Word(start));
                let ghost fields = obs::field_suffix(at,start,0);
                let ghost root_words = self.progress().root_words;
                let ghost was_edited = did_edit;
            }
            proof! {
                assert(Frame::words(frame).skip(start)[0] == original.skip(start)[0]);
                assert(Frame::words(frame)[start] == original[start]);
            }
            let (next, replacement) = {
                let grouped = self.group(frame, index);
                proof_decl! {
                    let ghost begun = self.progress().history;
                    let ghost entry = self.progress().history.last();
                    let ghost beginning = |k:obs::Key| k == group_key;
                }
                proof! {
                    obs::fresh_subset(prior,untouched,beginning);
                    obs::recorded(prior,begun,group_key,beginning);
                    render::preserve_missed(prior,begun,at,base,beginning);
                    assert(begun.skip(prior.len() as int) =~= seq![begun.last()]);
                    obs::preserve_source(prior,begun,root_words,at);
                    obs::combine(old(self).progress().history,prior,begun,region,beginning);
                    obs::preserve_fresh(prior,begun,beginning,untouched,fields);
                    obs::preserve_fresh(prior,begun,beginning,untouched,|k:obs::Key| k == word_key);
                    if grouped is Err {
                        order::step_suffix(prior,prior,begun,base);
                        order::append(first,prior,begun,here,work,progress_at,End::Cut);
                    }
                }
                let (next, Group { prefix, kind, .. }) = grouped?;
                proof_decl! { let ghost selected_group = begun.last(); let ghost later = obs::group_suffix(at,next as int); }
                proof! {
                    obs::edited_reply(selected_group);
                    assert(!obs::edited(seq![selected_group]));
                    obs::preserve_fresh(prior,begun,beginning,untouched,later);
                }
                let replacement = match kind {
                    Kind::Word(word) => {
                        let checked = self.edit(frame, index, word, prefix);
                        proof! {
                            let progress = self.progress().history;
                            let word = |k:obs::Key| k == word_key;
                            obs::recorded(begun,progress,word_key,word);
                            obs::preserve_source(begun,progress,root_words,at);
                            let body = progress.skip(begun.len() as int);
                            assert(body =~= seq![progress.last()]);
                            obs::edited_reply(progress.last());
                            order::step_suffix(prior,begun,progress,base);
                            assert(progress.skip(prior.len() as int) =~= seq![entry,progress.last()]);
                            if checked is Err {
                                order::append(first,prior,progress,here,work,progress_at,End::Cut);
                            }
                            obs::combine(old(self).progress().history,begun,progress,region,word);
                            obs::preserve_fresh(begun,progress,word,later,later);
                        }
                        let replacement = checked?;
                        did_edit |= replacement.is_some();
                        proof! {
                            let log=self.progress().history;
                            assert(begun.push(log.last()) =~= log);
                            let body=|k:obs::Key| k == word_key;
                            render::preserve_missed(begun,log,at,base,body);
                            assert(obs::edited(self.progress().history.skip(base)) == (was_edited || replacement is Some));
                        }
                        replacement
                    }
                    Kind::Files { paths, separator } => {
                        proof! {
                            obs::lookup_observed(begun,begun.len()-1);
                            assert(entry == Reply::Group(at,start,Some((next as int,prefix@,Shape::Fields(paths@,separator)))));
                        }
                        let selection = self.fields(frame, index, paths, separator, depth);
                        proof! {
                            let progress = self.progress().history;
                            let complete = selection is Ok;
                            let item=progress.skip(prior.len() as int);
                            assert(item =~= seq![entry]+progress.skip(begun.len() as int));
                            assert(item[0]==entry && item.skip(1)=~=progress.skip(begun.len() as int));
                            if !complete {
                                assert(order::segment(item.skip(1),here,Work::Fields(start,paths@),End::Cut));
                                order::append(first,prior,progress,here,work,progress_at,End::Cut);
                            }
                            order::step_suffix(prior,begun,progress,base);
                            obs::combine(old(self).progress().history,begun,progress,region,fields);
                            obs::preserve_fresh(begun,progress,fields,later,later);
                        }
                        let (selection, missed_here) = selection?;
                        proof! {
                            let log=self.progress().history;
                            render::extend_missed(begun,log,at,base);
                            assert(!S::FILE_RELATIVE ==> !(selection is Rebase));
                            let edit=paths::meaning(selection);
                            assert(order::item(log.skip(prior.len() as int),here,work,progress_at,
                                order::group_result(before_words,next as int,prefix@,edit.replacement())));
                            assert(obs::edited(self.progress().history.skip(base)) == (was_edited || selection is Stage));
                        }
                        invalid_rebase |= missed_here;
                        did_edit |= matches!(selection, paths::PathEdit::Stage(_));
                        match selection {
                            paths::PathEdit::Keep => None,
                            paths::PathEdit::Stage(word) | paths::PathEdit::Rebase(word) => {
                                Some(replay::prefixed(prefix, word))
                            }
                        }
                    }
                };
                (next, replacement)
            };
            proof! {
                obs::preserve_source(prior,self.progress().history,root_words,at);
                assert(obs::edited(self.progress().history.skip(base)) == did_edit);
            }
            proof_decl! {
                let ghost actual=match &replacement {
                    Some(word) => before_words.update((next-1) as int,word@),
                    None => before_words,
                };
            }
            proof! {
                assert(obs::grows(prior,self.progress().history,untouched));
                order::append(first,prior,self.progress().history,here,work,progress_at,End::At(next as int,actual));
                assert forall|i:int| next <= i < len implies #[trigger] actual[i]==original[i] by {
                    assert(before_words[i]==before_words.skip(start)[i-start]);
                    assert(original[i]==original.skip(start)[i-start]);
                }
                assert(actual.skip(next as int) =~= original.skip(next as int));
            }
            index = next;
            if let Some(word) = replacement {
                replay::replace_word(&mut frame.args, index - 1, word);
            }
        }
        if did_edit && invalid_rebase {
            proof! {
                let log=self.progress().history;
                assert(log.take(base) =~= old(self).progress().history);
                let scope=(base,depth as nat,!S::FILE_RELATIVE);
                assert(order::ledger_closed(log,scope.0,at,original,scope.1,scope.2,Frame::words(frame))) by {
                    reveal(order::ledger_closed);
                }
                assert(replay::group_end(log,at));
                replay::missed_completed_frame(log,self.progress().root_words,at,original,Frame::words(frame),scope);
                order::completed(log.skip(base),here,original,Frame::words(frame));
            }
            return Err(self.reject(frame.source(), GrammarError::InvalidRebase));
        }
        proof! {
            assert(original.take(len as int) =~= original);
            assert(Frame::words(frame).take(len as int) =~= Frame::words(frame));
        }
        Ok(did_edit)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(result =>
        requires old(self).progress().ready(),
            obs::keys(old(self).progress().history).no_duplicates(),
            paths::operand(old(self).progress().history,Frame::address(frame),group as int) == Some((input@,sep)),
            Frame::path(frame) == obs::origin(old(self).progress().history,Frame::address(frame)),
            S::FILE_RELATIVE ==> (Frame::path(frame) matches Some(path) ==> load::absolute_path(path)),
            obs::source(old(self).progress().history,old(self).progress().root_words,Frame::address(frame)) is Some,
            obs::fresh(old(self).progress().history,obs::field_suffix(Frame::address(frame),group as int,0)),
        ensures {
            let before=old(self).progress().history;
            let log=final(self).progress().history;
            let here=replay::occurrence::<Self>(frame,depth as nat);
            &&& replay::traversal_result(old(self).progress(), final(self).progress(), result)
            &&& order::segment(log.skip(before.len() as int),here,Work::Fields(group as int,input@),
                match result { Ok((edit,_)) => End::Done(paths::meaning(edit)), Err(_) => End::Cut })
            &&& obs::keys(final(self).progress().history).no_duplicates()
            &&& obs::grows(old(self).progress().history, final(self).progress().history,
                obs::field_suffix(Frame::address(frame),group as int,0))
            &&& result matches Ok((value, invalid_rebase)) ==> {
                let log=final(self).progress().history;
                let at=Frame::address(frame);
                &&& replay::group_end(log,at)
                &&& log.last() matches Reply::Field(address,index,_,Ok(None)) && address==at && index==group
                &&& (!S::FILE_RELATIVE ==> !(value is Rebase))
                &&& ((value is Stage) == obs::edited(log.skip(old(self).progress().history.len() as int)))
                &&& invalid_rebase == render::missed(log,at,before.len() as int)
            }
        },
        decreases depth, 1int,
    ))]
    #[cfg_attr(verus_keep_ghost, verifier::rlimit(80))]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    #[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
    pub(super) fn fields(
        &mut self,
        frame: &Frame<'_>,
        group: usize,
        input: &[u8],
        sep: Option<u8>,
        depth: u8,
    ) -> Result<(PathEdit, bool), Failure> {
        proof_decl! {
            let ghost at = Frame::address(frame);
            let ghost initial = self.progress();
            let ghost base = initial.history.len() as int;
            let ghost lane = obs::field_suffix(at,group as int,0);
            let ghost work=Work::Fields(group as int,input@);
            let ghost here=replay::occurrence::<Self>(frame,depth as nat);
        }
        let mut cursor = 0;
        let mut changed = false;
        let mut invalid_rebase = false;
        let mut edits = ByteEdits::new(input);
        proof! {
            assert(self.progress().history.skip(base) =~= Seq::<Reply>::empty());
            assert(order::segment(self.progress().history.skip(base),here,work,End::Scan(0,PathEdit::Keep))) by { reveal(order::segment); }
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant self.progress().input_origin == initial.input_origin,
                self.progress().bytes_left <= initial.bytes_left, self.progress().fault is None,
                self.progress().root_words == initial.root_words,
                order::segment(self.progress().history.skip(base),here,work,End::Scan(cursor as int,paths::pending(&edits,changed))),
                obs::keys(self.progress().history).no_duplicates(),
                obs::grows(initial.history,self.progress().history,lane),
                obs::fresh(self.progress().history,obs::field_suffix(at,group as int,cursor as int)),
                cursor <= input.len(), edits.original() == input@, edits.cursor().unwrap_or(0) <= cursor,
                edits.cursor() is None ==> !changed && edits.value() == input@,
                !S::FILE_RELATIVE && !changed ==> edits.cursor() is None,
                changed == obs::edited(self.progress().history.skip(base)),
                invalid_rebase == render::missed(self.progress().history,at,base),
            decreases input.len()-cursor,
        ))]
        loop {
            proof_decl! {
                let ghost prior = self.progress();
                let ghost previous = paths::pending(&edits,changed);
                let ghost scan_start = End::Scan(cursor as int,previous);
            }
            proof! {
                obs::settles(initial.history,prior.history,lane,(at,obs::Site::Group(group as int)));
                obs::preserve_source(initial.history,prior.history,initial.root_words,at);
            }
            let next = self.next_file(frame, group, input, sep, cursor);
            proof! {
                let key = (at,obs::Site::Field(group as int,cursor as int));
                let untouched = obs::field_suffix(at,group as int,cursor as int);
                obs::fresh_subset(prior.history,untouched,|k:obs::Key| k == key);
                obs::recorded(prior.history,self.progress().history,key,|k:obs::Key| k == key);
                let log = self.progress().history;
                render::preserve_missed(prior.history,log,at,base,|k:obs::Key| k == key);
                obs::combine(initial.history,prior.history,log,lane,|k:obs::Key| k == key);
                obs::settles(initial.history,log,lane,(at,obs::Site::Group(group as int)));
                obs::settles(initial.history,log,lane,(at,obs::Site::Read));
                let single = log.skip(prior.history.len() as int);
                assert(single =~= seq![log.last()]);
                let returned = next;
                if returned is Err || (returned matches Ok(Some(field)) && !field.valid(cursor as int,input@.len())) {
                    order::append(initial.history,prior.history,log,here,work,scan_start,End::Cut);
                }
            }
            let Some(field) = next? else {
                proof! {
                    let log = self.progress().history;
                    assert(log.last() == Reply::Field(at,group as int,cursor as int,Ok(None)));
                    obs::edited_reply(log.last());
                    order::step_suffix(prior.history,prior.history,log,base);
                    order::append(initial.history,prior.history,log,here,work,scan_start,End::Done(previous));
                }
                let value = match edits.finish() {
                    None => PathEdit::Keep,
                    Some(text) if changed => PathEdit::Stage(text),
                    Some(text) => PathEdit::Rebase(text),
                };
                return Ok((value, invalid_rebase));
            };
            if !field.in_bounds(cursor, input.len()) {
                return Err(self.reject(frame.source(), GrammarError::InvalidSpan));
            }
            let start_byte = field.span.start;
            let end_byte = field.span.end;
            proof_decl! {
                let ghost scanned = self.progress().history;
                let ghost scan = self.progress().history.last();
                let ghost prior_cursor = cursor as int;
                let ghost child_at = at.push((group as int,start_byte as int));
                let ghost child_region = obs::subtree(child_at);
                let ghost field_key = (at,obs::Site::Field(group as int,prior_cursor));
                let ghost past_field = |k:obs::Key| k == field_key;
                let ghost pending = obs::field_suffix(at,group as int,cursor as int);
                let ghost future = obs::field_suffix(at,group as int,field.next as int);
                let ghost encode_key = (at,obs::Site::Encode(group as int,prior_cursor));
            }
            proof! {
                obs::preserve_fresh(prior.history,scanned,past_field,pending,child_region);
                obs::lookup_observed(scanned,scanned.len()-1);
                assert(obs::lookup(scanned,field_key) == Some(Reply::Field(at,group as int,prior_cursor,Ok(Some(field)))));
            }
            let decision = self.visit(frame, group, input, &field, depth);
            proof! {
                let current = self.progress().history;
                assert forall|key:obs::Key| #[trigger] child_region(key) implies key.0 != at by {
                    assert(child_at.len() <= key.0.len());
                }
                render::preserve_missed(scanned,current,at,base,child_region);
                obs::combine(initial.history,scanned,current,lane,child_region);
                obs::preserve_fresh(prior.history,scanned,past_field,pending,future);
                obs::preserve_fresh(scanned,current,child_region,future,future);
                obs::preserve_fresh(prior.history,scanned,past_field,pending,|k:obs::Key| k == encode_key);
                obs::preserve_fresh(scanned,current,child_region,|k:obs::Key| k == encode_key,|k:obs::Key| k == encode_key);
                let body = current.skip(scanned.len() as int);
                let complete = decision is Ok;
                if body.len() > 0 { assert(child_region(current.last().key())); }
                order::step_suffix(prior.history,scanned,current,base);
                if !complete || decision matches Ok(PathEdit::Keep) {
                    let end=if complete { End::Scan(field.next as int,previous) } else { End::Cut };
                    assert(order::item(seq![scan]+body,here,work,scan_start,end)) by {
                        assert(current.skip(prior.history.len() as int) =~= seq![scan]+body);
                        assert((seq![scan]+body).skip(1) =~= body);
                        reveal(order::field_tail);
                        if body.len()>0 { assert(child_at.len()<=body.last().key().0.len()); }
                    }
                    order::append(initial.history,prior.history,current,here,work,scan_start,end);
                }
            }
            let decision = decision?;
            cursor = field.next;
            let staged = matches!(decision, PathEdit::Stage(_));
            proof_decl! { let ghost child_edit=paths::meaning(decision); }
            proof! { assert(S::FILE_RELATIVE || staged || decision is Keep); }
            let decoded = match decision {
                PathEdit::Keep => continue,
                PathEdit::Rebase(v) | PathEdit::Stage(v) => v,
            };
            proof_decl! { let ghost before_encode = self.progress().history; let ghost path = decoded@; }
            proof! {
                obs::settles(initial.history,before_encode,lane,(at,obs::Site::Group(group as int)));
                obs::lookup_prefix(scanned,before_encode,field_key);
                assert(render::staged_at(before_encode,child_at,path) == staged);
            }
            let encoded = self.encode_file(
                frame,
                group,
                #[cfg(verus_keep_ghost)]
                verus_exec_expr!(Ghost(prior_cursor)),
                decoded,
                sep,
            );
            proof! {
                let current = self.progress().history;
                let value = match &encoded { Some(bytes) => Some(bytes@), None => None };
                obs::lookup_prefix(before_encode,current,field_key);
                let only = |k:obs::Key| k == encode_key;
                obs::recorded(before_encode,current,encode_key,only);
                render::extend_missed(before_encode,current,at,base);
                assert(render::missed(current,at,before_encode.len() as int) == (encoded is None));
                obs::combine(initial.history,before_encode,current,lane,only);
                obs::preserve_fresh(before_encode,current,only,future,future);
                let body = current.skip(scanned.len() as int);
                assert(body.drop_last() =~= before_encode.skip(scanned.len() as int));
                assert(body =~= body.drop_last()+seq![current.last()]);
                obs::edited_join(body.drop_last(),seq![current.last()]);
                let complete = !staged || encoded is Some;
                let updated=previous.commit(input@,start_byte as int,end_byte as int,value,staged);
                let end=if complete { End::Scan(field.next as int,updated) } else { End::Cut };
                order::step_suffix(prior.history,scanned,current,base);
                assert(body.drop_last().len()>0 && body.drop_last().last()==before_encode.last());
                assert(render::staged_at(body.drop_last(),child_at,path)==staged);
                assert(child_edit == if staged { PathEdit::Stage(path) } else { PathEdit::Rebase(path) });
                assert(order::item(seq![scan]+body,here,work,scan_start,end)) by {
                    assert(current.skip(prior.history.len() as int) =~= seq![scan]+body);
                    assert((seq![scan]+body).skip(1) =~= body);
                    reveal(order::field_tail);
                }
                order::append(initial.history,prior.history,current,here,work,scan_start,end);
            }
            let Some(value) = encoded else {
                if staged {
                    return Err(self.reject(None, GrammarError::InvalidPath));
                }
                invalid_rebase = true;
                continue;
            };
            edits.replace(start_byte..end_byte, &value);
            changed |= staged;
        }
    }

    // The plain-argv owner harness must establish that it never asks to traverse a path.
    #[cfg(kani)]
    pub(super) fn no_includes(
        &mut self,
        _: &Frame<'_>,
        _: usize,
        _: &[u8],
        _: Option<u8>,
        _: u8,
    ) -> Result<(PathEdit, bool), Failure> {
        unreachable!("the model supplies ordinary argv words")
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).progress().ready(),
            obs::keys(old(self).progress().history).no_duplicates(),
            S::FILE_RELATIVE ==> (Frame::path(parent) matches Some(path) ==> load::absolute_path(path)),
            Frame::path(parent) == obs::origin(old(self).progress().history,Frame::address(parent)),
            paths::request(old(self).progress().history,S::FILE_RELATIVE) == Some((
                Frame::address(parent).push((group as int,field.span.start as int)),
                paths::resolved(paths::directory(S::FILE_RELATIVE,Frame::path(parent)),field.filename(input@)))),
            obs::fresh(old(self).progress().history,obs::subtree(Frame::address(parent).push((group as int,field.span.start as int)))),
            field.valid(0, input@.len()),
        ensures {
            &&& replay::traversal_result(old(self).progress(), final(self).progress(), r)
            &&& order::child_visit(final(self).progress().history.skip(old(self).progress().history.len() as int),
                replay::occurrence::<Self>(parent,depth as nat),
                group as int,field.span.start as int,field.filename(input@),
                match r { Ok(value) => Some(paths::meaning(value)), Err(_) => None })
            &&& obs::keys(final(self).progress().history).no_duplicates()
            &&& obs::grows(old(self).progress().history,final(self).progress().history,
                obs::subtree(Frame::address(parent).push((group as int,field.span.start as int))))
            &&& r matches Ok(decision) ==> {
                let at = Frame::address(parent);
                let place = at.push((group as int,field.span.start as int));
                let log = final(self).progress().history;
                let spelling = field.filename(input@);
                let child_trace = log.skip(old(self).progress().history.len() as int);
                &&& (!S::FILE_RELATIVE ==> !(decision is Rebase))
                &&& ((decision is Stage) == obs::edited(child_trace))
                &&& decision matches PathEdit::Stage(path) ==> log.len()>0 &&
                    (log.last() matches Reply::Stage(reg) && reg.address == place && reg.image.path == path@ && path.len() > 0)
                &&& !(decision is Stage) ==> !(log.last() matches Reply::Stage(reg) && reg.address == place)
                &&& depth > 0 && child_trace.len() > 0
            }
        },
        decreases depth, 0int,
    ))]
    #[cfg_attr(verus_keep_ghost, verifier::rlimit(90))]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    fn visit(
        &mut self,
        parent: &Frame<'_>,
        group: usize,
        input: &[u8],
        field: &IncludeField,
        depth: u8,
    ) -> Result<PathEdit, replay::Failure> {
        proof_decl! {
            let ghost parent_address = Frame::address(parent);
            let ghost at = parent_address.push((group as int,field.span.start as int));
            let ghost here = replay::occurrence::<Self>(parent,depth as nat);
            let ghost prior_state = self.progress();
            let ghost region = obs::subtree(at);
            let ghost spelling = field.filename(input@);
        }
        let start = field.span.start;
        let original = match &field.decoded {
            Some(path) => path.as_slice(),
            None => &input[start..field.span.end],
        };
        let rebased =
            crate::unix_path::rebase(load::base(parent.source(), S::FILE_RELATIVE), original);
        let path = match &rebased {
            Some(path) => path.as_slice(),
            None => original,
        };
        proof! {
            let base = paths::directory(here.relative,here.source);
            assert(original@ == spelling);
            assert(path@ == paths::resolved(base,spelling));
            assert(!S::FILE_RELATIVE ==> path@ == spelling);
            assert(paths::rebase_value(rebased) == if base is Some && !load::absolute_path(spelling) { Some(path@) } else { None });
        }
        let Some(child_depth) = depth.checked_sub(1) else {
            proof! {
                let suffix = self.progress().history.skip(prior_state.history.len() as int);
                assert(suffix =~= Seq::<Reply>::empty());
                assert(order::child_visit(suffix,here,group as int,field.span.start as int,spelling,None)) by {
                    reveal(order::child_visit);
                }
            }
            return Err(self.reject(Some(path), GrammarError::Depth));
        };
        let loaded = self.load(parent, group, start, path);
        proof_decl! { let ghost entered = self.progress().history; }
        proof! {
            let key = (at,obs::Site::Read);
            obs::fresh_subset(prior_state.history,region,|k:obs::Key| k == key);
            obs::recorded(prior_state.history,self.progress().history,key,region);
            obs::lookup_observed(self.progress().history,self.progress().history.len()-1);
            let suffix = self.progress().history.skip(prior_state.history.len() as int);
            assert(suffix =~= seq![self.progress().history.last()]);
            if loaded is Err {
                assert(suffix[0] == Reply::Read(at,path@,None));
                assert(order::child_visit(suffix,here,group as int,field.span.start as int,spelling,None)) by {
                    reveal(order::child_visit);
                }
            }
            let groups = obs::group_suffix(at,0);
            obs::preserve_fresh(prior_state.history,self.progress().history,|k:obs::Key| k == key,region,groups);
        }
        let mut child = loaded?;
        proof_decl! {
            let ghost original_args = Frame::words(&child);
            let ghost data = entered.last()->Read_2->Some_0;
        }
        proof! {
            assert(at.len() > 0);
            assert(data.prepared == original_args);
            assert(entered.last() == Reply::Read(at,path@,Some(data)));
            assert(obs::source(entered,self.progress().root_words,at) == Some(original_args));
            assert(obs::origin(entered,at) == Some(data.source));
        }
        let result = self.words(&mut child, child_depth);
        proof_decl! {
            let ghost append = self.progress().history;
            let ghost body = append.skip(entered.len() as int);
            let ghost suffix = append.skip(prior_state.history.len() as int);
            let ghost child_here = order::Occurrence { at, source:Some(data.source), depth:child_depth as nat, ..here };
        }
        proof! {
            let groups = obs::group_suffix(at,0);
            assert(at =~= here.at.push((group as int,field.span.start as int)));
            assert(child_here.depth == (here.depth - 1) as nat);
            obs::combine(prior_state.history,entered,append,region,groups);
            if body.len() > 0 { assert(groups(append.last().key())); }
            else { assert(append == entered); }
            assert(!(append.last() matches Reply::Stage(reg) && reg.address==at));
            order::step_suffix(prior_state.history,entered,append,prior_state.history.len() as int);
            assert(entered =~= prior_state.history.push(entered.last()));
            assert(suffix =~= seq![entered.last()]+body);
            assert(suffix[0] == Reply::Read(at,path@,Some(data)));
            assert(load::opened(data,here.relative,path@));
            assert(append =~= entered+body);
            assert(order::walk_prefix(body,child_here,original_args,
                if result is Ok { order::End::At(original_args.len() as int,Frame::words(&child)) } else { order::End::Cut }));
            obs::edited_reply(entered.last());
            assert forall|i:int| 0<=i<body.len() implies groups(#[trigger] body[i].key()) by {
                assert(append[entered.len()+i] == body[i]);
            }
            obs::edited_join(seq![entered.last()],body);
            assert(result matches Ok(edited) ==> edited == obs::edited(suffix));
            if result != Ok(true) {
                let choice = if result is Ok {
                    Some(paths::unchanged(paths::rebase_value(rebased)))
                } else { None };
                let end = if result is Ok { order::End::At(original_args.len() as int,Frame::words(&child)) } else { order::End::Cut };
                close_visit(prior_state.history,entered.last(),body,None,here,child_here,
                    group as int,field.span.start as int,spelling,data,end,choice);
            }
        }
        if !result? {
            return Ok(match rebased {
                Some(path) => PathEdit::Rebase(path),
                None => PathEdit::Keep,
            });
        }
        proof_decl! { let ghost before = self.progress(); let ghost rewritten=Frame::words(&child); }
        proof! {
            assert(result == Ok(true));
            ready_stage(entered,before.history,child_here,data,rewritten);
            assert(replay::staged_arguments(before.history,entered.len() as int,Frame::address(&child),
                Frame::path(&child)->Some_0,Frame::words(&child),child_depth as nat,S::FILE_RELATIVE));
        }
        #[cfg(verus_keep_ghost)]
        let label = S::staged_name();
        #[cfg(not(verus_keep_ghost))]
        let label = S::STAGED_NAME;
        let staged = self.stage(child, child_depth, label);
        proof! {
            let groups = obs::group_suffix(at,0);
            let key = (at,obs::Site::Stage);
            let only = |k:obs::Key| k == key;
            obs::preserve_fresh(prior_state.history,entered,|k:obs::Key| k == (at,obs::Site::Read),region,only);
            obs::preserve_fresh(entered,before.history,groups,only,only);
            obs::recorded(before.history,self.progress().history,key,region);
            let reply = self.progress().history.last();
            let body = before.history.skip(entered.len() as int);
            if body.len() > 0 { assert(groups(before.history.last().key())); }
            let complete = self.progress().history;
            let suffix = complete.skip(prior_state.history.len() as int);
            assert(suffix =~= seq![entered.last()]+body+seq![reply]);
            obs::edited_join(seq![entered.last()]+body,seq![reply]);
            assert(obs::edited(suffix));
            obs::combine(prior_state.history,before.history,self.progress().history,region,region);
            let choice = match &staged { Ok(path) => Some(PathEdit::Stage(path@)), Err(_) => None };
            close_visit(prior_state.history,entered.last(),body,Some(reply),here,child_here,
                group as int,field.span.start as int,spelling,data,
                order::End::At(original_args.len() as int,rewritten),choice);
        }
        Ok(PathEdit::Stage(staged?))
    }
}

verus! {
    #[verifier::spinoff_prover]
    proof fn ready_stage(entered:History, log:History, child:order::Occurrence,
        input:load::Input, words:Words)
        requires entered.len()>0,
            entered.last() matches Reply::Read(at,_,Some(data)) && at==child.at && data==input,
            child.source==Some(input.source), obs::origin(entered,child.at)==child.source,
            obs::grows(entered,log,obs::group_suffix(child.at,0)),
            order::walk_prefix(log.skip(entered.len() as int),child,input.prepared,
                order::End::At(input.prepared.len() as int,words)),
            obs::edited(log.skip(entered.len() as int)),
            !render::missed(log,child.at,entered.len() as int),
        ensures replay::staged_arguments(log,entered.len() as int,child.at,input.source,words,
            child.depth,child.relative),
    {
        reveal(order::ledger_closed);
        reveal(replay::staged_arguments);
        assert(log.take(entered.len() as int) =~= entered);
        assert(log[entered.len()-1] == entered.last());
    }

    #[verifier::spinoff_prover]
    proof fn close_visit(before:History, read:Reply, body:History, stage:Option<Reply>,
        here:order::Occurrence, child:order::Occurrence, group:int, start:int, spelling:Seq<u8>,
        input:load::Input, end:order::End, choice:Option<PathEdit<Seq<u8>>>)
        requires here.depth>0,
            child==(order::Occurrence { at:here.at.push((group,start)),source:Some(input.source),
                depth:(here.depth-1) as nat,..here }),
            read==Reply::Read(child.at, paths::resolved(paths::directory(here.relative,here.source),spelling),Some(input)),
            load::opened(input,here.relative,read->Read_1),
            order::walk_prefix(body,child,input.prepared,end),
            obs::fresh(body,|k:obs::Key| k.0 == child.at && (k.1==obs::Site::Read || k.1==obs::Site::Stage)),
            !here.relative && stage is None && end is At ==> end->At_1 == input.prepared,
            end is Cut || (end matches order::End::At(cursor,_) && cursor == input.prepared.len()),
            end matches order::End::At(_,revised) ==> revised.len() == input.prepared.len(),
            stage is Some ==> obs::edited(body) && !render::missed(before.push(read)+body,child.at,(before.len()+1) as int),
            match stage {
                Some(Reply::Stage(reg)) => reg.address==child.at && reg.depth==child.depth
                    && end==order::End::At(input.prepared.len() as int,reg.image.words)
                    && choice==Some(PathEdit::Stage(reg.image.path)),
                Some(Reply::FailedStage(at)) => at==child.at && end is At && choice is None,
                Some(_) => false,
                None => {
                    let base=paths::directory(here.relative,here.source);
                    let rebased=if base is Some && !load::absolute_path(spelling) { Some(read->Read_1) } else { None };
                    &&& (body.len()>0 ==> body.last().key()!=(child.at,obs::Site::Stage))
                    &&& if end is Cut { choice is None }
                        else { !obs::edited(body) && choice==Some(paths::unchanged(rebased)) }
                },
            },
        ensures order::child_visit(match stage { Some(reply) => seq![read]+body+seq![reply], None => seq![read]+body },
            here,group,start,spelling,choice),
    {
        reveal(order::child_visit);
        if let Some(reply) = stage {
            let visit=seq![read]+body+seq![reply];
            assert(visit[0]==read && visit.last()==reply);
            assert(visit.subrange(1,visit.len() as int-1) =~= body);
        } else {
            let visit=seq![read]+body;
            assert(visit[0]==read && visit.subrange(1,visit.len() as int) =~= body);
        }
        if stage is Some {
            assert forall|i:int| 0<=i<body.len() implies !render::refused(#[trigger] body[i],child.at) by {
                assert((before.push(read)+body)[before.len()+1+i] == body[i]);
            }
        }
        if let order::End::At(cursor,revised) = end {
            order::completed(body,child,input.prepared,revised);
        }
    }
}
