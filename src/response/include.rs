//! Walk argv and each included file in depth-first order.
use super::issue::GrammarError;
#[cfg(not(verus_keep_ghost))]
use super::{Group, Kind, Syntax, Walker, load, replay};
use crate::byte_edits::ByteEdits;
#[cfg(verus_keep_ghost)]
use crate::{
    chronology::{self as order, End, Work},
    load,
    model::{Address, Words},
    observations::{self as obs, History, Reply, Shape},
    option::{Group, Kind},
    paths, render, replay,
    response_walker::{Inputs, Syntax, Walker},
};
use replay::{Failure, Frame};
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
            S::FILE_RELATIVE ==> (Frame::path(old(frame)) matches Some(path) ==> load::absolute_path(path)),
            obs::fresh(old(self).log(),obs::group_suffix(Frame::address(old(frame)),0)),
            obs::source(old(self).log(),old(self).origin().root,Frame::address(old(frame))) == Some(Frame::words(old(frame))),
            Frame::path(old(frame)) == obs::origin(old(self).log(),Frame::address(old(frame))),
        ensures {
            let at = Frame::address(old(frame));
            &&& final(self).observed(old(self),r)
            &&& order::walk_prefix(final(self).log().skip(old(self).log().len() as int),
                replay::occurrence::<S>(old(frame),depth as nat),Frame::words(old(frame)),
                if r is Ok { End::At(Frame::words(old(frame)).len() as int,Frame::words(final(frame))) } else { End::Cut })
            &&& Frame::address(final(frame)) == at
            &&& Frame::path(final(frame)) == Frame::path(old(frame))
            &&& obs::keys(final(self).log()).no_duplicates()
            &&& obs::grows(old(self).log(),final(self).log(),obs::group_suffix(at,0))
            &&& r matches Ok(edited) ==> {
                let log=final(self).log();
                &&& edited ==> final(frame).args is Owned
                &&& Frame::words(final(frame)).len() == Frame::words(old(frame)).len()
                &&& (!edited || !render::missed(log,at,old(self).log().len() as int))
                    && ((!S::FILE_RELATIVE && !edited) ==> Frame::words(final(frame))==Frame::words(old(frame)))
                    && (edited == obs::edited(final(self).log().skip(old(self).log().len() as int)))
            }
        },
        decreases depth, 2int,
    ))]
    #[cfg_attr(verus_keep_ghost, verifier::rlimit(80))]
    pub(super) fn words(&mut self, frame: &mut Frame<'_>, depth: u8) -> Result<bool, Failure> {
        proof_decl! {
            let ghost at = Frame::address(frame);
            let ghost region = obs::group_suffix(at,0);
            let ghost original = Frame::words(frame);
            let ghost work = Work::Frame(original);
            let ghost first=self.log();
            let ghost base=first.len() as int;
            let ghost here=replay::occurrence::<S>(frame,depth as nat);
        }
        let len = replay::args_slice(&frame.args).len();
        let mut index = 0;
        let mut changes = Changes {
            edited: false,
            missed: false,
        };
        proof! {
            assert(self.log().skip(base) =~= Seq::<Reply>::empty());
            assert(order::segment(Seq::<Reply>::empty(),here,work,End::At(0,original))) by {
                reveal(order::segment);
            }
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                old(self).ready(), at == Frame::address(old(frame)), original == Frame::words(old(frame)),
                len == original.len(), work == Work::Frame(original), region == obs::group_suffix(at,0),
                first == old(self).log(), base == first.len(),
                here == replay::occurrence::<S>(old(frame),depth as nat),
                self.origin() == old(self).origin(),
                self.left() <= old(self).left(), self.ready(),
                Frame::address(frame) == at, Frame::words(frame).len() == len,
                index <= len,
                Frame::path(frame) == Frame::path(old(frame)),
                index>0 ==> replay::group_end(self.log(),at),
                changes.edited ==> index > 0 && frame.args is Owned,
                changes.edited == obs::edited(self.log().skip(base)),
                obs::keys(self.log()).no_duplicates(),
                S::FILE_RELATIVE ==> (Frame::path(frame) matches Some(path) ==> load::absolute_path(path)),
                here == replay::occurrence::<S>(frame,depth as nat),
                order::segment(self.log().skip(base),here,work,End::At(index as int,Frame::words(frame))),
                obs::grows(old(self).log(),self.log(),region),
                obs::fresh(self.log(),obs::group_suffix(at,index as int)),
                Frame::words(frame).skip(index as int) == original.skip(index as int),
                !S::FILE_RELATIVE && !changes.edited ==> Frame::words(frame)==original,
                render::missed(self.log(),at,base) == changes.missed,
                obs::source(self.log(),self.origin().root,at) == Some(original),
                Frame::path(frame) == obs::origin(self.log(),at),
            decreases len-index,
        ))]
        while index < len {
            proof_decl! {
                let ghost start = index as int;
                let ghost before_words = Frame::words(frame);
                let ghost progress_at = End::At(start,before_words);
                let ghost prior = self.log();
                let ghost group_key = (at,obs::Site::Group(start));
                let ghost word_key = (at,obs::Site::Word(start));
                let ghost root_words = self.origin().root;
            }
            proof! {
                assert(Frame::words(frame).skip(start)[0] == original.skip(start)[0]);
                assert(Frame::words(frame)[start] == original[start]);
            }
            let (next, replacement) = {
                let grouped = self.group(frame, index);
                proof_decl! {
                    let ghost begun = self.log();
                    let ghost entry = self.log().last();
                }
                proof! {
                    obs::appended(prior,begun,group_key);
                    render::extend_missed(prior,begun,at,base);
                    assert(begun.skip(prior.len() as int) =~= seq![begun.last()]);
                    obs::preserve_source(prior,begun,root_words,at);
                    if grouped is Err {
                        order::step_suffix(prior,prior,begun,base);
                        order::append(first,prior,begun,here,work,progress_at,End::Cut);
                    }
                }
                let (next, Group { prefix, kind, .. }) = grouped?;
                proof! { obs::edited_reply(entry); }
                let replacement = match kind {
                    Kind::Word(word) => {
                        let checked = self.edit(frame, index, word, prefix);
                        proof! {
                            let progress = self.log();
                            obs::appended(begun,progress,word_key);
                            obs::preserve_source(begun,progress,root_words,at);
                            let body = progress.skip(begun.len() as int);
                            assert(body =~= seq![progress.last()]);
                            obs::edited_reply(progress.last());
                            order::step_suffix(prior,begun,progress,base);
                            render::extend_missed(begun,progress,at,base);
                            assert(progress.skip(prior.len() as int) =~= seq![entry,progress.last()]);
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
                            obs::lookup_observed(begun,begun.len()-1);
                            assert(entry == Reply::Group(at,start,Some((next as int,prefix@,Shape::Fields(paths@,separator)))));
                        }
                        let selection =
                            self.fields(frame, index, paths, separator, depth, &mut changes);
                        proof! {
                            let progress = self.log();
                            let complete = selection is Ok;
                            let item=progress.skip(prior.len() as int);
                            assert(item =~= seq![entry]+progress.skip(begun.len() as int));
                            assert(item[0]==entry && item.skip(1)=~=progress.skip(begun.len() as int));
                            if !complete {
                                assert(order::segment(item.skip(1),here,Work::Fields(start,paths@),End::Cut));
                                order::append(first,prior,progress,here,work,progress_at,End::Cut);
                            }
                            order::step_suffix(prior,begun,progress,base);
                            render::extend_missed(begun,progress,at,base);
                        }
                        let selection = selection?;
                        proof! {
                            let log=self.log();
                            let edit=replay::path_word(selection);
                            assert(order::item(log.skip(prior.len() as int),here,work,progress_at,
                                order::group_result(before_words,next as int,prefix@,edit)));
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
                obs::preserve_source(prior,self.log(),root_words,at);
                assert(obs::edited(self.log().skip(base)) == changes.edited);
            }
            index = next;
            if let Some(word) = replacement {
                replay::replace_word(&mut frame.args, index - 1, word);
            }
            proof! {
                let actual = Frame::words(frame);
                order::append(first,prior,self.log(),here,work,progress_at,End::At(next as int,actual));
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
                assert(order::ledger_closed(log,scope.0,at,original,scope.1,scope.2,Frame::words(frame))) by {
                    reveal(order::ledger_closed);
                }
                assert(replay::invalid_frame(log,self.origin().root,at)) by { reveal(replay::invalid_frame); }
                order::completed(log.skip(base),here,original,Frame::words(frame));
            }
            return Err(self.reject(frame.source(), GrammarError::InvalidRebase));
        }
        Ok(changes.edited)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(result =>
        requires old(self).ready(),
            obs::keys(old(self).log()).no_duplicates(),
            paths::operand(old(self).log(),Frame::address(frame),group as int) == Some((input@,sep)),
            Frame::path(frame) == obs::origin(old(self).log(),Frame::address(frame)),
            S::FILE_RELATIVE ==> (Frame::path(frame) matches Some(path) ==> load::absolute_path(path)),
            obs::source(old(self).log(),old(self).origin().root,Frame::address(frame)) is Some,
            obs::fresh(old(self).log(),obs::field_suffix(Frame::address(frame),group as int,0)),
        ensures {
            let before=old(self).log();
            let log=final(self).log();
            let here=replay::occurrence::<S>(frame,depth as nat);
            &&& final(self).observed(old(self),result)
            &&& order::segment(log.skip(before.len() as int),here,Work::Fields(group as int,input@),
                match result { Ok(edit) => End::Done(replay::path_word(edit)), Err(_) => End::Cut })
            &&& obs::keys(final(self).log()).no_duplicates()
            &&& obs::grows(old(self).log(), final(self).log(),
                obs::field_suffix(Frame::address(frame),group as int,0))
            &&& result matches Ok(value) ==> {
                let log=final(self).log();
                let at=Frame::address(frame);
                &&& replay::group_end(log,at)
                &&& log.last() matches Reply::Field(address,index,_,Ok(None)) && address==at && index==group
                &&& final(changes).edited == (old(changes).edited || obs::edited(log.skip(before.len() as int)))
                &&& final(changes).missed == (old(changes).missed || render::missed(log,at,before.len() as int))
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
        group: usize,
        input: &[u8],
        sep: Option<u8>,
        depth: u8,
        changes: &mut Changes,
    ) -> Result<Option<Vec<u8>>, Failure> {
        proof_decl! {
            let ghost at = Frame::address(frame);
            let ghost initial = *self;
            let ghost base = initial.log().len() as int;
            let ghost lane = obs::field_suffix(at,group as int,0);
            let ghost work=Work::Fields(group as int,input@);
            let ghost here=replay::occurrence::<S>(frame,depth as nat);
        }
        let mut cursor = 0;
        let mut edits = ByteEdits::new(input);
        let directory = load::base(frame.source(), S::FILE_RELATIVE);
        proof! {
            assert(self.log().skip(base) =~= Seq::<Reply>::empty());
            assert(order::segment(self.log().skip(base),here,work,End::Scan(0,None))) by { reveal(order::segment); }
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                old(self).ready(), initial == *old(self), base == initial.log().len(), at == Frame::address(frame),
                work == Work::Fields(group as int,input@), here==replay::occurrence::<S>(frame,depth as nat),
                lane == obs::field_suffix(at,group as int,0),
                paths::operand(initial.log(),at,group as int)==Some((input@,sep)),
                obs::source(initial.log(),initial.origin().root,at) is Some,
                Frame::path(frame)==obs::origin(initial.log(),at),
                crate::response_walker::spelling(directory)==paths::directory(S::FILE_RELATIVE,Frame::path(frame)),
                self.origin() == initial.origin(),
                self.left() <= initial.left(), self.ready(),
                order::segment(self.log().skip(base),here,work,End::Scan(cursor as int,edits.pending())),
                obs::keys(self.log()).no_duplicates(),
                obs::grows(initial.log(),self.log(),lane),
                obs::fresh(self.log(),obs::field_suffix(at,group as int,cursor as int)),
                cursor <= input.len(), edits.original() == input@, edits.cursor().unwrap_or(0) <= cursor,
                edits.cursor() is None ==> changes.edited == old(changes).edited && edits.value() == input@,
                !S::FILE_RELATIVE && !changes.edited ==> edits.cursor() is None,
                changes.edited == (old(changes).edited || obs::edited(self.log().skip(base))),
                changes.missed == (old(changes).missed || render::missed(self.log(),at,base)),
            decreases input.len()-cursor,
        ))]
        loop {
            proof_decl! {
                let ghost prior = self.log();
                let ghost previous = edits.pending();
                let ghost scan_start = End::Scan(cursor as int,previous);
            }
            proof! {
                obs::preserve_source(initial.log(),prior,initial.origin().root,at);
                obs::lookup_prefix(initial.log(),prior,(at,obs::Site::Group(group as int)));
            }
            let next = self.next_file(frame, group, input, sep, cursor);
            proof! {
                let key = (at,obs::Site::Field(group as int,cursor as int));
                obs::appended(prior,self.log(),key);
                let log = self.log();
                render::extend_missed(prior,log,at,base);
                obs::preserve_source(initial.log(),log,initial.origin().root,at);
                obs::lookup_prefix(initial.log(),log,(at,obs::Site::Group(group as int)));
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
                    assert(log.last() == Reply::Field(at,group as int,cursor as int,Ok(None)));
                    obs::edited_reply(log.last());
                    order::step_suffix(prior,prior,log,base);
                    order::append(initial.log(),prior,log,here,work,scan_start,End::Done(previous));
                }
                return Ok(edits.finish());
            };
            if !field.in_bounds(cursor, input.len()) {
                return Err(self.reject(frame.source(), GrammarError::InvalidSpan));
            }
            let start_byte = field.span.start;
            let end_byte = field.span.end;
            proof_decl! {
                let ghost scanned = self.log();
                let ghost scan = self.log().last();
                let ghost prior_cursor = cursor as int;
                let ghost child_at = at.push((group as int,start_byte as int));
                let ghost child_region = obs::subtree(child_at);
                let ghost field_key = (at,obs::Site::Field(group as int,prior_cursor));
                let ghost encode_key = (at,obs::Site::Encode(group as int,prior_cursor));
            }
            proof! {
                obs::lookup_observed(scanned,scanned.len()-1);
                assert(obs::lookup(scanned,field_key) == Some(Reply::Field(at,group as int,prior_cursor,Ok(Some(field)))));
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
                assert(replay::path_word(rebased) == crate::unix_path::rebased(paths::directory(here.relative,here.source),original@));
            }
            // A new child path always wins. A rebase is provisional until this
            // frame has a replacement and must itself be staged.
            let decision = self.visit(frame, group, start_byte, path, depth);
            proof! {
                let current = self.log();
                assert forall|key:obs::Key| #[trigger] child_region(key) implies key.0 != at by {
                    assert(child_at.len() <= key.0.len());
                }
                render::preserve_missed(scanned,current,at,base,child_region);
                let body = current.skip(scanned.len() as int);
                let complete = decision is Ok;
                if body.len() > 0 { assert(child_region(current.last().key())); }
                order::step_suffix(prior,scanned,current,base);
                if !complete || (decision == Ok(None) && rebased is None) {
                    let end=if complete { End::Scan(field.next as int,previous) } else { End::Cut };
                    assert(order::item(seq![scan]+body,here,work,scan_start,end)) by {
                        assert(current.skip(prior.len() as int) =~= seq![scan]+body);
                        assert((seq![scan]+body).skip(1) =~= body);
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
                obs::lookup_prefix(scanned,before_encode,field_key);
                obs::lookup_prefix(initial.log(),before_encode,(at,obs::Site::Group(group as int)));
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
                let current = self.log();
                let value = match &encoded { Some(bytes) => Some(bytes@), None => None };
                obs::lookup_prefix(before_encode,current,field_key);
                obs::appended(before_encode,current,encode_key);
                render::extend_missed(before_encode,current,at,base);
                assert(render::missed(current,at,before_encode.len() as int) == (encoded is None));
                let body = current.skip(scanned.len() as int);
                assert(body.drop_last() =~= before_encode.skip(scanned.len() as int));
                assert(body =~= body.drop_last()+seq![current.last()]);
                obs::edited_join(body.drop_last(),seq![current.last()]);
                let complete = !staged || encoded is Some;
                let updated=render::commit(previous,input@,start_byte as int,end_byte as int,value);
                let end=if complete { End::Scan(field.next as int,updated) } else { End::Cut };
                order::step_suffix(prior,scanned,current,base);
                assert(body.drop_last().len()>0 && body.drop_last().last()==before_encode.last());
                assert(render::staged_at(body.drop_last(),child_at,path)==staged);
                assert(order::item(seq![scan]+body,here,work,scan_start,end)) by {
                    assert(current.skip(prior.len() as int) =~= seq![scan]+body);
                    assert((seq![scan]+body).skip(1) =~= body);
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
        _: usize,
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
            paths::request(old(self).log(),S::FILE_RELATIVE) == Some((
                Frame::address(parent).push((group as int,start as int)),path@)),
            obs::fresh(old(self).log(),obs::subtree(Frame::address(parent).push((group as int,start as int)))),
        ensures {
            &&& final(self).observed(old(self),r)
            &&& order::child_visit(final(self).log().skip(old(self).log().len() as int),
                replay::occurrence::<S>(parent,depth as nat),
                group as int,start as int,path@,
                match r { Ok(value) => Ok(replay::path_word(value)), Err(_) => Err(()) })
            &&& obs::keys(final(self).log()).no_duplicates()
            &&& obs::grows(old(self).log(),final(self).log(),
                obs::subtree(Frame::address(parent).push((group as int,start as int))))
            &&& r matches Ok(decision) ==> {
                let at = Frame::address(parent);
                let place = at.push((group as int,start as int));
                let log = final(self).log();
                let child_trace = log.skip(old(self).log().len() as int);
                &&& ((decision is Some) == obs::edited(child_trace))
                &&& decision matches Some(path) ==> log.len()>0 &&
                    (log.last() matches Reply::Stage(reg) && reg.address == place && reg.image.path == path@ && path.len() > 0)
                &&& decision is None ==> !(log.last() matches Reply::Stage(reg) && reg.address == place)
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
        start: usize,
        path: &[u8],
        depth: u8,
    ) -> Result<Option<Vec<u8>>, replay::Failure> {
        proof_decl! {
            let ghost parent_address = Frame::address(parent);
            let ghost at = parent_address.push((group as int,start as int));
            let ghost here = replay::occurrence::<S>(parent,depth as nat);
            let ghost prior_state = self.log();
        }
        let Some(child_depth) = depth.checked_sub(1) else {
            proof! {
                let suffix = self.log().skip(prior_state.len() as int);
                assert(suffix =~= Seq::<Reply>::empty());
                assert(order::child_visit(suffix,here,group as int,start as int,path@,Err(()))) by {
                    reveal(order::child_visit);
                }
            }
            return Err(self.reject(Some(path), GrammarError::Depth));
        };
        let loaded = self.load(parent, group, start, path);
        proof_decl! { let ghost entered = self.log(); }
        proof! {
            let key = (at,obs::Site::Read);
            obs::appended(prior_state,self.log(),key);
            obs::lookup_observed(self.log(),self.log().len()-1);
            let suffix = self.log().skip(prior_state.len() as int);
            assert(suffix =~= seq![self.log().last()]);
            if loaded is Err {
                assert(suffix[0] == Reply::Read(at,path@,None));
                assert(order::child_visit(suffix,here,group as int,start as int,path@,Err(()))) by {
                    reveal(order::child_visit);
                }
            }
        }
        let mut child = loaded?;
        proof_decl! {
            let ghost original_args = Frame::words(&child);
            let ghost data = entered.last()->Read_2->Some_0;
        }
        proof! {
            assert(at.len()>0);
        }
        let result = self.words(&mut child, child_depth);
        proof_decl! {
            let ghost append = self.log();
            let ghost body = append.skip(entered.len() as int);
            let ghost suffix = append.skip(prior_state.len() as int);
            let ghost child_here = order::Occurrence { at, source:Some(data.source), depth:child_depth as nat, ..here };
        }
        proof! {
            let groups = obs::group_suffix(at,0);
            assert(suffix[0]==entered.last() && suffix.subrange(1,suffix.len() as int) =~= body);
            assert forall|i:int| 0<=i<body.len() implies groups(#[trigger] body[i].key()) by {
                assert(append[entered.len()+i]==body[i]);
            }
            if body.len()>0 { assert(groups(body.last().key())); }
            if result is Ok { order::completed(body,child_here,original_args,Frame::words(&child)); }
            if result != Ok(true) {
                let choice = if result is Ok { Ok(None) } else { Err(()) };
                assert(order::child_visit(suffix,here,group as int,start as int,path@,choice)) by {
                    reveal(order::child_visit);
                    assert(suffix.len()>1 ==> suffix.last()==body.last());
                }
                assert(suffix =~= seq![entered.last()]+body);
                obs::edited_reply(entered.last());
                obs::edited_join(seq![entered.last()],body);
            }
        }
        if !result? {
            return Ok(None);
        }
        proof! {
            assert(append.take(entered.len() as int) =~= entered);
            assert(replay::staged_arguments(append,entered.len() as int,Frame::address(&child),Frame::path(&child)->Some_0,
                Frame::words(&child),child_depth as nat,S::FILE_RELATIVE)) by {
                reveal(replay::staged_arguments);
                reveal(order::ledger_closed);
            }
        }
        #[cfg(verus_keep_ghost)]
        let label = S::staged_name();
        #[cfg(not(verus_keep_ghost))]
        let label = S::STAGED_NAME;
        let staged = self.stage(child, child_depth, label);
        proof! {
            obs::appended(append,self.log(),(at,obs::Site::Stage));
            let visit = self.log().skip(prior_state.len() as int);
            let reply = self.log().last();
            assert(visit[0]==entered.last() && visit.last()==reply);
            assert(visit.subrange(1,visit.len() as int-1) =~= body);
            assert forall|i:int| 0<=i<body.len() implies !render::refused(#[trigger] body[i],at) by {
                assert(append[entered.len()+i] == body[i]);
            }
            let choice = match &staged { Ok(path) => Ok(Some(path@)), Err(_) => Err(()) };
            assert(order::child_visit(visit,here,group as int,start as int,path@,choice)) by {
                reveal(order::child_visit);
            }
            assert(visit =~= seq![entered.last()]+body+seq![reply]);
            obs::edited_join(seq![entered.last()],body);
            obs::edited_join(seq![entered.last()]+body,seq![reply]);
        }
        Ok(Some(staged?))
    }
}
