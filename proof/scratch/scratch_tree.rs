//! Namespace effects allowed by the public `std::fs::remove_dir_all` call.

use crate::native_path_status::{self as status, Subject::NoFollowPath};
use crate::{native_commit, native_unlink, prepare};
use vstd::prelude::*;

verus! {
    #[verus::trusted]
    pub(crate) type Path = Seq<Seq<u8>>;
    #[verus::trusted]
    pub(in crate::scratch_lease) closed spec fn under(target:Path,path:Path)->bool {
        path.len()>=target.len() && path.take(target.len() as int)==target
    }
    #[verus::trusted]
    pub(crate) struct CoordinateScope {
        pub(crate) names:Map<native_unlink::Name,Path>,
        pub(crate) directories:Set<nat>,
        pub(crate) root:(Seq<u8>,native_unlink::Name),
    }

    impl crate::native_dirstream::DirectoryScope for CoordinateScope {
        closed spec fn root(self,path:Seq<u8>)->crate::native_dirstream::RootLookup {
            if self.root.0 == path { Some(self.root) } else { None }
        }
        closed spec fn directories(self)->Set<nat> { self.directories }
    }

    impl CoordinateScope {
        pub(crate) open spec fn target(self) -> Path {
            self.names[self.root.1]
        }
    }

    pub(crate) closed spec fn layout(scope:CoordinateScope,entries:native_unlink::Entries)->bool {
        &&& scope.names.contains_key(scope.root.1)
        &&& forall|key:native_unlink::Name, other:native_unlink::Name|
            #[trigger] scope.names.contains_key(key) && #[trigger] scope.names.contains_key(other) &&
            scope.names[key]==scope.names[other] ==> key==other
        &&& forall|key:native_unlink::Name,name:Seq<u8>| {
            scope.names.contains_key(key) && under(scope.target(),scope.names[key]) && entries.contains_key(key) &&
            scope.directories.contains(entries[key]) && prepare::component(name) ==>
            (#[trigger] scope.names.contains_key((entries[key],name))) &&
                scope.names[(entries[key],name)]==scope.names[key].push(name)
        }
    }

    #[verus::trusted]
    closed spec fn reached(entries:native_unlink::Entries, directories:Set<nat>,
        at:native_unlink::Name, suffix:Path) -> Option<native_unlink::Name>
        decreases suffix.len(),
    {
        if suffix.len() == 0 { Some(at) }
        else if entries.contains_key(at) && directories.contains(entries[at]) && prepare::component(suffix[0]) {
            reached(entries,directories,(entries[at],suffix[0]),suffix.drop_first())
        } else { None }
    }

    #[verus::trusted]
    pub(crate) closed spec fn inside(scope:CoordinateScope, entries:native_unlink::Entries,
        root:native_unlink::Name, key:native_unlink::Name) -> bool {
        let root_path=scope.names[root];
        let path=scope.names[key];
        &&& scope.names.contains_key(root) && scope.names.contains_key(key)
        &&& entries.contains_key(key) && under(root_path,path)
        &&& reached(entries,scope.directories,root,path.skip(root_path.len() as int)) == Some(key)
    }

    proof fn reached_submap(small:native_unlink::Entries, initial:native_unlink::Entries,
        directories:Set<nat>, at:native_unlink::Name, suffix:Path)
        requires small.submap_of(initial), reached(small,directories,at,suffix) is Some,
        ensures reached(initial,directories,at,suffix) == reached(small,directories,at,suffix),
        decreases suffix.len(),
    {
        if suffix.len() > 0 {
            assert(small.contains_key(at));
            assert(initial[at] == small[at]);
            reached_submap(small,initial,directories,(small[at],suffix[0]),suffix.drop_first());
        }
    }

    pub(crate) proof fn inside_submap(scope:CoordinateScope, small:native_unlink::Entries,
        initial:native_unlink::Entries, root:native_unlink::Name, key:native_unlink::Name)
        requires small.submap_of(initial), inside(scope,small,root,key),
        ensures inside(scope,initial,root,key),
    {
        reached_submap(small,initial,scope.directories,root,scope.names[key].skip(scope.names[root].len() as int));
    }

    #[verus::trusted]
    pub(crate) open spec fn raw_outside(scope:CoordinateScope, entries:native_unlink::Entries,
        root:native_unlink::Name) -> native_unlink::Entries {
        entries.restrict(entries.dom().filter(|key:native_unlink::Name| !inside(scope,entries,root,key)))
    }

    pub(crate) open spec fn pruned<B:native_unlink::Namespace<Scope=CoordinateScope>,E>(
        before:&B,after:&B,result:Result<(),E>,
    )->bool {
        let frame=before.frame();
        &&& after.frame().scope==frame.scope
        &&& prepare::confined(frame.scope,frame.scope.root.1,true,frame.entries,after.frame().entries,result)
    }

    proof fn dropping_unmapped_binding_changes_outside(scope:CoordinateScope, entries:native_unlink::Entries,
        root:native_unlink::Name, binding:native_unlink::Name)
        requires scope.names.contains_key(root), !scope.names.contains_key(binding), entries.contains_key(binding),
        ensures raw_outside(scope,entries.remove(binding),root) != raw_outside(scope,entries,root),
    {
        assert(raw_outside(scope,entries,root).contains_key(binding));
        assert(!raw_outside(scope,entries.remove(binding),root).contains_key(binding));
    }

    proof fn absent_ancestor_keeps_binding_outside(scope:CoordinateScope, entries:native_unlink::Entries,
        root:native_unlink::Name, binding:native_unlink::Name, suffix:Path)
        requires scope.names.contains_key(root), scope.names.contains_key(binding), entries.contains_key(binding),
            under(scope.names[root],scope.names[binding]), suffix==scope.names[binding].skip(scope.names[root].len() as int),
            suffix.len() >= 2, !entries.contains_key((entries[root],suffix[0])),
        ensures raw_outside(scope,entries,root).contains_key(binding),
    {
        reveal_with_fuel(reached,2);
    }

    pub(crate) open spec fn named_admitted<B:native_unlink::Namespace<Scope=CoordinateScope>>(io:&B,path:Seq<u8>)->bool {
        let scope=io.frame().scope;
        &&& io.returning_context() && io.frame().stable
        &&& layout(scope,io.frame().entries) && scope.root.0==path
        &&& io.frame().entries.contains_key(scope.root.1)
    }

    pub(crate) open spec fn named_directory<B:native_unlink::Namespace<Scope=CoordinateScope>>(
        io:&B,path:Seq<u8>,slot:u32,
    )->bool {
        &&& named_admitted(io,path)
        &&& native_commit::current_slots(io).contains_key(slot)
        &&& native_commit::current_slots(io)[slot].directory == Some(io.frame().entries[io.frame().scope.root.1])
    }

    pub(crate) open spec fn removal<K:status::History>(before:&K,after:&K,path:Seq<u8>,r:std::io::Result<()>) -> bool {
        let n = before.status_history().len();
        let sample = after.status_history()[n as int];
        &&& before.status_history().is_prefix_of(after.status_history())
        &&& after.status_history().len() > n && sample.subject == NoFollowPath(path)
        &&& r matches Err(e) ==> crate::std_wait::io_errno(&e) is Some
        &&& match sample.report {
            Err(errno) => r matches Err(e) && crate::std_wait::io_errno(&e)==Some(errno) && status::preserved(before,after) && after.status_history().len()==n+1,
            Ok(_) => after.history()==before.history().push((
                native_commit::Call::RemoveTree(path),native_commit::unit_reply(super::io_reply(r)))),
        }
    }

    pub(crate) trait Branch: native_unlink::Namespace<Scope=CoordinateScope> + status::History + Sized {
        // One returning std::fs::remove_dir_all call, including its initial no-follow sample.
        fn remove_dir_all(&mut self,slot:Ghost<u32>,path:&std::path::Path)->(r:std::io::Result<()>)
            requires !crate::std_path::spelling(path).contains(0u8), named_directory(old(self),crate::std_path::spelling(path),slot@),
            ensures native_commit::retains(old(self),final(self)),
                native_commit::current_slots(final(self))==native_commit::current_slots(old(self)), final(self).allocations()==old(self).allocations(),
                final(self).frame().stable==old(self).frame().stable,
                final(self).returning_context()==old(self).returning_context(),
                removal(old(self),final(self),crate::std_path::spelling(path),r),
                pruned(old(self),final(self),r);
    }
}
