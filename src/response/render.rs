//! Edits derived from the completed occurrences of a response walk.

use super::{
    chronology::{Child, Field, FieldTail, Fields, Frame, Group, group_entry},
    model::Words,
    observations::Reply,
    paths::PathEdit,
};
use crate::byte_edits::splice;
use vstd::prelude::*;

verus! {

pub(super) struct Change {
    pub start: int,
    pub end: int,
    pub complete: bool,
    pub replacement: Option<Seq<u8>>,
    pub changed: bool,
    pub missed: bool,
}
pub(super) struct Arguments {
    pub next: int,
    pub lawful: bool,
    pub words: Words,
    pub changed: bool,
    pub missed: bool,
}

impl Arguments {
    pub(super) open spec fn initial(words:Words) -> Self { Self { next: 0, lawful: true, words, changed: false, missed: false } }

    pub(super) open spec fn apply(self,head:Change) -> Self {
        Self {
            next: head.end,
            lawful: self.lawful && head.complete && head.start == self.next && head.start < head.end <= self.words.len(),
            words: match head.replacement { Some(bytes) => self.words.update(head.end-1,bytes), None => self.words },
            changed: self.changed || head.changed,
            missed: self.missed || head.missed,
        }
    }
}
// Each complete group can change only its final word. Edits at later groups
// preserve selected slots and leave the original bytes beyond the cursor.
proof fn at_slot(changes:Seq<Change>,original:Words,pos:int,selected:Option<int>)
    requires
        0 <= pos <= original.len(),
        changes.fold_left(Arguments::initial(original),|a:Arguments,c:Change| a.apply(c)).lawful,
        if let Some(i) = selected { pos < original.len() && 0 <= i < changes.len() && changes[i].end == pos+1 }
            else { changes.fold_left(Arguments::initial(original),|a:Arguments,c:Change| a.apply(c)).next <= pos },
    ensures {
        let args = changes.fold_left(Arguments::initial(original),|a:Arguments,c:Change| a.apply(c));
        &&& args.words.len() == original.len()
        &&& pos < original.len() ==> args.words[pos] == match selected { Some(i) => changes[i].replacement.unwrap_or(original[pos]), None => original[pos] }
        &&& (selected is Some ==> pos < args.next)
    },
    decreases changes.len(),
{
    if changes.len() == 0 {
        assert(changes.fold_left(Arguments::initial(original),|a:Arguments,c:Change| a.apply(c)) == Arguments::initial(original));
    } else {
        let before = changes.drop_last();
        let next = before.fold_left(Arguments::initial(original),|a:Arguments,c:Change| a.apply(c));
        let last = changes.last();
        let index = (changes.len()-1) as int;
        changes.lemma_fold_left_split(Arguments::initial(original),|a:Arguments,c:Change| a.apply(c),index);
        assert(changes.skip(index) =~= seq![last]);
        assert(changes.take(index) =~= before);
        assert(changes.fold_left(Arguments::initial(original),|a:Arguments,c:Change| a.apply(c)) == next.apply(last));
        if selected == Some(index) {
            assert(next.next < last.end);
            at_slot(before,original,pos,None);
        } else {
            if let Some(i) = selected {
                assert(before[i] == changes[i]);
            }
            at_slot(before,original,pos,selected);
            assert(pos != last.end-1);
        }
    }
}

// An included file contributes an optional splice at the field that opened it.
// Rendering a field never examines any replies made by its child.
pub(super) struct FieldEdits {
    pub edit: PathEdit<Seq<u8>>,
    pub missed: bool,
}

impl FieldEdits {
    pub(super) open spec fn initial() -> Self { Self { edit:PathEdit::Keep, missed:false } }

    pub(super) open spec fn replacement(self) -> Option<Seq<u8>> {
        match self.edit {
            PathEdit::Keep => None,
            PathEdit::Rebase(text) | PathEdit::Stage(text) => Some(text),
        }
    }

    pub(super) open spec fn apply(self,input:Seq<u8>,field:Field) -> Self {
        if let Some(Reply::Encode(_,_,start,path,reply)) = field.encoded {
            let staged = field.child matches Child::Loaded(_,_,Some(Reply::Stage(reg))) && reg.image.path==path;
            match reply {
                Some(bytes) => {
                    let text = splice(input.len(),self.replacement().unwrap_or(input),start,
                        field.scan->Field_3->Ok_0->Some_0.span.end as int,bytes);
                    Self { edit:if staged || self.edit is Stage { PathEdit::Stage(text) } else { PathEdit::Rebase(text) }, ..self }
                },
                None => Self { missed:self.missed || !staged, ..self },
            }
        } else { self }
    }
}

#[verifier::opaque]
pub(super) open spec fn file_edits(fields: Fields,input:Seq<u8>) -> FieldEdits {
    fields.items.fold_left(FieldEdits::initial(),|before:FieldEdits,field:Field| before.apply(input,field))
}

pub(super) proof fn append_field(fields:Fields,input:Seq<u8>,field:Field)
    ensures file_edits(Fields { items:fields.items.push(field), ..fields },input)
        == file_edits(fields,input).apply(input,field),
{
    reveal(file_edits);
    let next=fields.items.push(field);
    next.lemma_fold_left_split(FieldEdits::initial(),|before:FieldEdits,x:Field| before.apply(input,x),fields.items.len() as int);
    assert(next.take(fields.items.len() as int) =~= fields.items);
    assert(next.skip(fields.items.len() as int) =~= seq![field]);
}

pub(super) open spec fn group(item:Group) -> Change {
    let entry = group_entry(item);
    let start = entry->Group_1;
    let (end,prefix,_) = entry->Group_2->Some_0;
    let (replacement,changed,missed,complete) = match item {
        Group::Word(_,Some(Reply::Word(_,_,word))) => (word.replacement,word.replacement is Some,false,true),
        Group::Paths(_,fields) => {
            let input = entry->Group_2->Some_0.2->Fields_0;
            let edit = file_edits(fields,input);
            (edit.replacement(),edit.edit is Stage,edit.missed,
                fields.tail matches FieldTail::Scan(Reply::Field(_,_,_,Ok(None))))
        },
        _ => (None,false,false,false),
    };
    Change { start,end,complete,changed,missed,replacement:match replacement {
        Some(bytes) => Some(prefix+bytes), None => None,
    } }
}

#[verifier::opaque]
pub(super) open spec fn frame(tree:Frame,original:Words) -> Arguments {
    tree.groups.map_values(|item:Group| group(item)).fold_left(Arguments::initial(original),|before:Arguments,head:Change| before.apply(head))
}

pub(super) proof fn append_group_edit(tree:Frame,original:Words,item:Group)
    ensures frame(Frame { groups:tree.groups.push(item), ..tree },original) == frame(tree,original).apply(group(item)),
{
    reveal(frame);
    let before=tree.groups.map_values(|item:Group| group(item));
    let next=tree.groups.push(item).map_values(|item:Group| group(item));
    assert(next =~= before.push(group(item)));
    next.lemma_fold_left_split(Arguments::initial(original),|before:Arguments,head:Change| before.apply(head),before.len() as int);
    assert(next.take(before.len() as int) =~= before);
    assert(next.skip(before.len() as int) =~= seq![group(item)]);
}

pub(super) proof fn selected_frame_word(tree:Frame,original:Words,k:int)
    requires 0 <= k < tree.groups.len(), frame(tree,original).lawful,
        0 < group(tree.groups[k]).end <= original.len(),
    ensures {
        let change=group(tree.groups[k]);
        let index=change.end-1;
        frame(tree,original).words[index]==change.replacement.unwrap_or(original[index])
        && frame(tree,original).words.len()==original.len()
    },
{
    reveal(frame);
    let position=group(tree.groups[k]).end-1;
    at_slot(tree.groups.map_values(|item:Group| group(item)),original,position,Some(k));
}

pub(super) proof fn frame_tail(tree:Frame,original:Words,index:int)
    requires frame(tree,original).lawful, 0 <= frame(tree,original).next <= index <= original.len(),
    ensures frame(tree,original).words.len()==original.len(), frame(tree,original).words.skip(index)==original.skip(index),
{
    reveal(frame);
    let groups=tree.groups.map_values(|item:Group| group(item));
    at_slot(groups,original,original.len() as int,None);
    assert forall|i:int| 0 <= i < original.len()-index implies
        #[trigger] frame(tree,original).words.skip(index)[i] == original.skip(index)[i] by {
        at_slot(groups,original,index+i,None);
    }
    assert(frame(tree,original).words.skip(index) =~= original.skip(index));
}

}
