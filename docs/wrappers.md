# Linux executable wrappers

## Installed layout

Install the shim at the public path and the vendor program beside it as
`.<name>-wrapped`. The shim resolves `/proc/self/exe` and preserves the
caller's `argv[0]`. Use `Tool::use_installed_name` to pass the public path
instead, or `Tool::set_vendor` to select a different executable.

For Nix packages, add `install-adjacent-wrapper-hook` from this flake to
`nativeBuildInputs` and call `installAdjacentWrapper` with the installed
vendor executable and prebuilt shim. The filesystem must support atomic
rename exchange and directory sync. See [installation failure and recovery](design.md#adjacent-installation).

```nix
postInstall = ''
  installAdjacentWrapper "$out/bin/my-tool" ${lib.getExe myToolAdapter}
'';
```

Multiple launchers can share a runner built with
`wrap_tool!(launcher => adapter)`. Put any private launcher options first,
then the public launcher's absolute path, then the caller's arguments. Each
private option is one argument beginning with `--`, so pass values in the
same argument, for example `--backend=/some/bin`. The adapter reads these
options through `Tool::launcher_options`. The runner consumes them and the
absolute path, then locates the neighboring `.<name>-wrapped` executable.
The remaining argument bytes and the original `argv[0]` follow the same
rules as for a standalone shim.

## Writing an adapter

Use `wrap_tool!` once in each wrapper executable. Use
`wrap_tool!(Some("my-tool"), adapter)` to specify the name or
`wrap_tool!(None, adapter)` to use the installed filename. The macro installs a
startup hook that captures closed standard descriptors and the inherited
`SIGPIPE` disposition before Rust initializes its runtime.

Choose the launch and editing APIs according to the tool's policy.

| Use case | Adapter call site |
| --- | --- |
| Pass the caller's arguments through | Call `tool.forward()`. See the [pass-through shim](../src/bin/tool-wrapper.rs). |
| Wait and relay exit status | Call `tool.supervise()` with the current arguments. Use `Tool::run_command` to inspect the outcome of a configured command or pass a scratch lease. |
| Run custom post-processing after a successful exit | Call `Tool::run_then` with the configured command, optional scratch directory, and callback. |
| Inspect or rewrite nested response files | Use `response::visit` or `response::rewrite` with the tool's grammar. See the [GNU ar response-file example](../examples/rewrite-ar.rs). |
| Supply rewritten inputs | Stage bytes with `InputFiles::stage`, attach the descriptors to the argument list with `PreparedArgs`, then launch. See the [staged input example](../examples/stage-input.rs). |
| Rewrite a regular input or fresh output | `InputFiles::stage_rewrite` and `GeneratedFile::rewrite_text` accept editors that return `Ok(None)` to keep the bytes, `Ok(Some(bytes))` to replace them, or an error. [`GeneratedFile::edit`](../src/files.rs) documents cleanup after a failed output edit. |
| Fill an input after inspecting the arguments | Call `InputFiles::reserve` for a path and a file handle. Fill the file through the handle before launch. |
| Capture seekable output | Pass a clone of `files::anonymous_file` to `Command::stdout` and read the original handle after the child exits. |
| Normalize a generated file | Call `Tool::edit_output` with the command, expected output, and a callback. See the [archive example](../examples/normalize-ar.rs). |
| Publish a fresh artifact atomically | Enable the `publish` feature and call `Tool::publish_output`. See the [atomic copy example](../examples/publish-output.rs). |
| Normalize bytes returned by a compiler or linker API | Wrap the returned buffer in `Artifact::Bytes` and pass it to a format-specific helper. See the [artifact API](../src/artifact.rs). |

A supervised adapter can use the default command directly.

```rust
use std::process::ExitCode;
use tool_wrapper::wrap_tool;

fn main() -> ExitCode {
    wrap_tool!(Some("my-tool"), |tool| tool.supervise())
}
```

The shell examples use `cat`, `cp`, GNU `ar`, and Clang. From the repository
root, build the first examples and install their shims in a temporary directory.

```sh
cargo build --locked --release --features wrapper --examples
demo=$(mktemp -d)
install -m 755 target/release/examples/stage-input "$demo/cat"
ln -s "$(command -v cat)" "$demo/.cat-wrapped"
"$demo/cat"

install -m 755 target/release/examples/normalize-ar "$demo/ar"
ln -s "$(command -v ar)" "$demo/.ar-wrapped"
printf 'archive member\n' > "$demo/member"
"$demo/ar" crU "$demo/example.a" "$demo/member"
ar tv "$demo/example.a"
```

The archive example handles `crU` to demonstrate output editing. GNU `ar`
also provides its own deterministic mode through `D`.
[GNU ar command-line reference](https://sourceware.org/binutils/docs/binutils/ar-cmdline.html)

For fixed flags and environment settings in a Nix package, `makeBinaryWrapper`
can generate the executable wrapper during packaging.
[Nixpkgs wrapper hooks](https://github.com/NixOS/nixpkgs/blob/master/doc/stdenv/stdenv.chapter.md)

## Response files

Use `visit` to inspect arguments in expansion order. Pass the result of
`rewrite` to `Tool::with_prepared_args`. A change stages the affected file
and its ancestors. An unchanged invocation keeps its original arguments.
The defaults allow 15 levels and 64 MiB of reads. Use regular files whose
reported lengths agree with reading to EOF.

`visit_until` and `rewrite_until` accept `ControlFlow::Break(())` for cases
such as `--version`. Breaking discards pending edits and stops further
traversal. Each file is decoded and prepared in full before its first
callback, so malformed syntax in that file can still prevent a break.

A prepared command retains its inputs across launches and after the
originating `Tool` is dropped. Staged descriptors are above stderr.
The tool and its descendants must be able to read `/proc/self/fd` paths.

### Diagnosing a failure

Match [response::Error](../src/response/issue.rs) before formatting it.

| Case | What failed |
| --- | --- |
| `Load` | Resolution, [regular read](io-model.md#file-reads), decoding or preparation |
| `Grammar` | Grouping, field selection, replacement validation or traversal |
| `Callback` | The editor returned its own I/O error |
| `Stage` | The encoder refused a word at a zero-based position or storage failed |

Use `path()` for the filename and `io_error()` for the original cause when
available. `response::Error::into_io_error` boxes the typed error. Read the
errno from its cause. Different phases can have the same diagnostic.

For standalone reads keep the supplied path. Match `RewriteError` on
`Read`, `Edit` or `Store` before converting it to an I/O error.
`StoreError` retains the operation (`Create`, `Write` or `Duplicate`) and
source. `reserve` never writes. Extracting only `source` loses the operation.
[Storage failures](io-model.md#anonymous-input-failures)

### Choosing a grammar

- `Gnu` resolves `@file` from the working directory. It rejects ambiguous
  quoting and edits that turn ordinary words into includes. Use `./@name`
  for a relative filename beginning with `@`.
- For file-relative includes set `Syntax::FILE_RELATIVE`. Rewriting a
  parent makes untouched include paths absolute. Handle other path syntax
  in `prepare_file`. The [Clang example](../examples/rewrite-clang-config.rs)
  expands `<CFGDIR>` before relocation.
- `option_group` handles `--flag=value` and `--flag value` on the original
  bytes. An empty word is a value. Missing operands return
  `OptionError::MissingValue(name)`. The classifier's error is preserved.
- A custom `next_file` returns the decoded name, replacement span and
  next offset. Each file is visited before the next field is decoded.
  `encode_file` must preserve the meaning of one field in context. The
  walker keeps bytes outside edited spans. [Grammar API](../src/response.rs)

### Examples

To run the GNU response-file example, reuse the temporary directory and
build from above. This shim changes the first effective `crU` operation to
`crD`, selecting the tool's native deterministic mode.

```sh
install -m 755 target/release/examples/rewrite-ar "$demo/ar"
printf 'crU\n' > "$demo/operation.rsp"
printf '@operation.rsp "replayed archive.a" member\n' > "$demo/outer.rsp"
(cd "$demo" && ./ar @outer.rsp)
ar tv "$demo/replayed archive.a"
```

For a file-relative example, run the Clang shim against a nested config.

```sh
install -m 755 target/release/examples/rewrite-clang-config "$demo/clang"
ln -s "$(command -v clang)" "$demo/.clang-wrapped"
mkdir -p "$demo/config"
printf '@defines.cfg\n' > "$demo/config/root.cfg"
printf '%s\n' '-DWRAPPER_DEMO=0' > "$demo/config/defines.cfg"
printf 'WRAPPER_DEMO\n' |
  (cd "$demo" && ./clang --no-default-config --config=./config/root.cfg -E -P -x c -)
```

The shim changes `-DWRAPPER_DEMO=0` to `-DWRAPPER_DEMO=1`, so the demo
prints `1`. The [Clang comparison](../nix/tests/clang_config.py) covers
explicit Unix config paths with default configs disabled. The shim
rejects unsupported syntax such as backslash-newline continuation.

## Atomic output publishing

Use `Tool::publish_output` when the producer can write a fresh file in
a different directory and replacing the destination inode is acceptable.
The builder receives the same basename in a private sibling directory.
The producer must finish all writes, including those by descendants,
before returning. Keep the staged path and destination parent stable.
Use `PendingOutput` directly when no subprocess is needed.

If reservation sees no destination, publication uses `RENAME_NOREPLACE`.
An existing regular destination allows replacement in rename order.
The wrapper edits and syncs the file, renames it, then syncs the parent
through the same directory descriptor used for rename.

| Outcome | What the caller knows |
| --- | --- |
| `ProducerReturned(report)` | Publication was skipped. Inspect the command and restoration results. |
| `NotPublished(cause)` | This invocation did not install the file. |
| `PublicationUnknown(error)` | Rename failed. Check the destination before retrying. |
| `PublishedDurabilityUnknown(error)` | Rename succeeded and directory sync failed. |
| `PublishedDurably` | File and parent sync succeeded under the storage contract. |

Check `cleanup` separately. Staging removal can fail after successful
publication. Recovery by pathname assumes a durably linked parent.
[Linux rename](https://man7.org/linux/man-pages/man2/rename.2.html) · [Linux fsync](https://man7.org/linux/man-pages/man2/fsync.2.html)

The [copy example](../examples/publish-output.rs) can publish a normalized GNU
archive. Continue in the same demo directory after building the example.

```sh
cargo build --locked --release --features publish --example publish-output
install -m 755 target/release/examples/publish-output "$demo/cp"
ln -s "$(command -v cp)" "$demo/.cp-wrapped"
ar crU "$demo/source.a" "$demo/member"
"$demo/cp" "$demo/source.a" "$demo/published.a"
ar tv "$demo/published.a"
```

Remove the temporary directory with `rm -r -- "$demo"` after the demos.

## Invocation semantics

Use `Tool::exec` when the vendor should replace the shim at the same PID.
If it returns, **return its 127 immediately**. Hooks may already have
changed the process. The wrapper attempts to restore close-on-exec on
staged inputs. Standard descriptors closed at startup stay closed across
ordinary exec, even if the adapter set up redirection for them.

Use `Tool::run_command` when you need the raw outcome. It returns
`RunReport` without issuing a launch diagnostic or propagating status.
Inspect `restoration` even on failure. For a CLI, `into_cli_status` and
`supervise` use the following rules.

| Observation | CLI behavior |
| --- | --- |
| Setup or supervision failed | Return the original error, even if cleanup failed. |
| Lease attachment or spawn failed | Attempt a diagnostic and return 127. |
| Child exited | Return its code. After an exact zero wait word, a restoration failure returns the first error. |
| Child died by signal | Attempt to re-raise it. Return `128 + signal` if execution continues. |

`wrapper_main` uses the low byte of an adapter's successful result.
Startup or adapter error triggers a diagnostic attempt and status 1.
A child that exits 127 is distinct from a launch error in `RunReport`.
A child hook can exit before exec, so a child status alone cannot establish
that the vendor ran.

### Before supervising

- Run single-threaded. Own child reaping and blocked `SIGCHLD` consumption.
  Installing the temporary action can discard pending notifications even
  on failed launch. Siblings may remain waitable despite an inherited
  `SIG_IGN` or `SA_NOCLDWAIT`. Restoring the mask may deliver pending
  signals. Check `restoration_error()` before relying on restored state.
- Redirect output to a file or supply a pipe writer with a concurrent
  reader. Implicit stdout or stderr pipes trigger `InvalidInput` and
  best-effort child cleanup. The supervisor closes implicit stdin.
- Supervision selects the child process group, overriding a command's
  group setting. Terminal jobs may share the caller's group. Group delivery
  can cause duplicate signals. The wrapper mirrors a requested job-control
  stop only after a matching child stop. A stopped process needs resumption.
- Only the direct child is waited for. On a fatal error, inspect the
  cleanup result before assuming the child is gone. Descendants can outlive
  the wrapper and hold leases. See [signals, routing and reaping](io-model.md#process-effects).

### Completion and output

`Tool::run_then` releases the wrapper's scratch handle before calling the
completion function. Only a zero wait word with successful restoration
permits that call. A skipped callback is dropped before signal propagation.
A child can keep a lease after the wrapper releases its own handle.

Use `Tool::edit_output` for an in-place edit. Relative paths use the
command's working directory. The starting path must be absent or a regular
file with one link. Give concurrent invocations separate paths and keep
the file and its ancestors stable through cleanup. `ProducerReturned`
retains a skipped edit's report. `EditFailed` carries the editor error
and cleanup observation. `CloseFailed` leaves the path in place.

See the [public API index](public-coverage.md) and
[process lifecycle proof](verification.md#process-lifecycle).
