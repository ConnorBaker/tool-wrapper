once=${RUST_SOURCE}/core/src/cell/once.rs
mkdir -p "$out"
block() { echo '{'; sed -n "$1" "$once"; echo '}'; }
block '47p' | sed 's/OnceCell { inner: UnsafeCell::new(None) }/PCell::new(None)/' > "$out/fresh.inc"
block '159,160p' | sed -e 's/unsafe { \&mut \*self.inner.get() }/cell.borrow_mut(permission)/' \
  -e 's/Ok(slot.insert(value))/let _ = slot.insert(value);/' > "$out/native_insert.inc"
block '151,160p' | sed -e 's/self.get()/self.get(st)/' \
  -e '/let slot = unsafe/d' -e 's/Ok(slot.insert(value))/Ok(self.insert(value,st))/' > "$out/try_insert.inc"
block '192,194p' | sed -e 's/self.get_or_try_init(|| Ok::<T, !>(f()))/self.get_or_try_init(wrapped,want,st)/' \
  -e 's/Ok(val) => val,/Ok(val) => val, Err(()) => unreachable!(),/' > "$out/get_or_init.inc"
block '267,270p' | sed -e 's/self.get()/self.get(st)/' \
  -e 's/self.try_init(f)/self.try_init(f,want,st)/' > "$out/get_or_try_init.inc"
block '320,325p' | sed 's/self.try_insert(val)/self.try_insert(val,st)/' > "$out/try_init.inc"
# The checked Cache constructor repeats the const initializer per slot.
slots=$(sed -nE 's/^pub\(crate\) const SLOTS: usize = ([0-9]+);$/\1/p' ${SOURCE}/src/artifact/metadata_cache.rs)
{
  echo '['
  seq 0 "$((slots - 1))" | sed 's/.*/fresh_index::<C>(verus_exec_expr!(Ghost(&))),/'
  echo ']'
} > "$out/fresh_array.inc"
