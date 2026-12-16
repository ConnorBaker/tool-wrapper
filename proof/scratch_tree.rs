//! Namespace effects allowed by the public `std::fs::remove_dir_all` call.

use crate::{native_commit, native_fcntl::Target, native_metadata::Stat, native_unlink, prepare};
use vstd::prelude::*;

verus! {
    pub(crate) type Path = Seq<Seq<u8>>;
    type Namespace = Set<Path>;
    type Reply = Result<(), i32>;

    pub(in crate::scratch_lease) closed spec fn under(target:Path,path:Path)->bool {
        path.len()>=target.len() && path.take(target.len() as int)==target
    }
    pub(in crate::scratch_lease) closed spec fn subtree(entries:Namespace,target:Path)->Option<crate::cleanup::Tree> {
        if entries.contains(target) {Some(entries.filter(|p:Path| under(target,p) && p.len()>target.len()))} else {None}
    }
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

    closed spec fn layout(scope:CoordinateScope,entries:native_unlink::Entries)->bool {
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

    pub(crate) closed spec fn namespace_at(scope:CoordinateScope, entries:native_unlink::Entries)->Namespace {
        entries.dom().filter(|key:native_unlink::Name| scope.names.contains_key(key))
            .map(|key:native_unlink::Name| scope.names[key])
    }

    pub(crate) closed spec fn named_tree<B:native_unlink::Namespace<Scope=CoordinateScope>>(io:&B)->Option<crate::cleanup::Tree> {
        let scope=io.frame().scope;
        subtree(namespace_at(scope,io.frame().entries),scope.target())
    }

    pub(crate) closed spec fn named_outside<B:native_unlink::Namespace<Scope=CoordinateScope>>(io:&B)->crate::cleanup::Tree {
        let scope=io.frame().scope;
        namespace_at(scope,io.frame().entries).filter(|p:Path| !under(scope.target(),p))
    }

    pub(crate) closed spec fn named_admitted<B:native_unlink::Namespace<Scope=CoordinateScope>>(io:&B,path:Seq<u8>)->bool {
        let scope=io.frame().scope;
        &&& io.returning_context() && io.frame().stable
        &&& layout(scope,io.frame().entries) && scope.root.0==path
        &&& named_tree(io) is Some
    }

    pub(crate) closed spec fn traversal_scope<B:native_unlink::Namespace<Scope=CoordinateScope>>(io:&B) -> bool {
        let scope = io.frame().scope;
        &&& io.returning_context() && io.frame().stable
        &&& layout(scope,io.frame().entries)
    }

    pub(crate) proof fn admit_named_root<B:native_unlink::Namespace<Scope=CoordinateScope>>(io:&B,path:Seq<u8>,binding:native_unlink::Name)
        requires traversal_scope(io),
            crate::native_dirstream::DirectoryScope::root(io.frame().scope,path) == Some((path,binding)),
            io.frame().entries.contains_key(binding),
        ensures named_admitted(io,path),
    {
        let scope = io.frame().scope;
        let entries = io.frame().entries;
        assert(exists|key:native_unlink::Name| #[trigger] entries.contains_key(key)
            && scope.names.contains_key(key) && scope.names[key] == scope.target()) by {
            assert(binding == scope.root.1);
            assert(entries.contains_key(binding) && scope.names.contains_key(binding)
                && scope.names[binding] == scope.target());
        }
        let addressed_keys = entries.dom().filter(|key:native_unlink::Name| scope.names.contains_key(key));
        assert(addressed_keys.contains(binding));
        assert(namespace_at(scope,entries).contains(scope.target()));
    }

    pub(crate) proof fn same_named_scope<B:native_unlink::Namespace<Scope=CoordinateScope>>(before:&B,after:&B,path:Seq<u8>)
        requires before.frame()==after.frame(), before.returning_context()==after.returning_context(),
            named_admitted(before,path),
        ensures named_admitted(after,path), named_tree(before)==named_tree(after), named_tree(after) is Some,
            named_outside(before)==named_outside(after),
    {
        reveal(named_admitted);
        reveal(named_tree);
        reveal(named_outside);
    }

    pub(crate) trait Branch: native_unlink::Kernel<Scope = CoordinateScope> + Sized {
        // The rest of the library call after its initial no-follow sample.
        // Bindings stay stable. This boundary describes returning calls.
        fn remove_dir_all(&mut self, libc:Target, path:&[u8], observed:Stat) -> (r:Reply)
            requires !path@.contains(0u8), named_admitted(old(self),path@),
            ensures native_commit::retains(old(self),final(self)),
                final(self).slots()==old(self).slots(), final(self).allocations()==old(self).allocations(),
                final(self).frame().scope==old(self).frame().scope,
                final(self).frame().stable==old(self).frame().stable,
                final(self).returning_context()==old(self).returning_context(),
                final(self).frame().entries.submap_of(old(self).frame().entries),
                old(self).frame().unlinks.is_prefix_of(final(self).frame().unlinks),
                named_outside(final(self))==named_outside(old(self)),
                crate::cleanup::pruned(named_tree(old(self)).unwrap(),named_tree(final(self)),r);
    }

    pub(crate) fn run_named<B:Branch>(mut kernel:B,libc:Target,path:&[u8],observed:Result<Stat,i32>)->(r:(B,Reply))
        requires !path@.contains(0u8), named_admitted(&kernel,path@),
        ensures native_commit::retains(&kernel,&r.0),
            r.0.slots()==kernel.slots(), r.0.allocations()==kernel.allocations(),
            r.0.frame().scope==kernel.frame().scope,
            r.0.frame().stable==kernel.frame().stable,
            r.0.returning_context()==kernel.returning_context(),
            r.0.frame().entries.submap_of(kernel.frame().entries),
            r.0.frame().unlinks.len()>=kernel.frame().unlinks.len(),
            r.0.frame().unlinks.take(kernel.frame().unlinks.len() as int)==kernel.frame().unlinks,
            named_outside(&r.0)==named_outside(&kernel),
            crate::cleanup::pruned(named_tree(&kernel).unwrap(),named_tree(&r.0),r.1),
    {
        match observed {
            Ok(info) => {
                let reply = kernel.remove_dir_all(libc, path, info);
                (kernel, reply)
            },
            Err(error) => (kernel, Err(error)),
        }
    }
}
