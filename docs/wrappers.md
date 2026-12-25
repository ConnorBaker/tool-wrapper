# Linux executable wrappers

[Install the shim](#installed-layout) · [Choose an API](#writing-an-adapter) ·
[Run the demos](#examples) · [Migrate an adapter](#migrating-existing-adapters)

## Installed layout

Install the shim at the public path and the vendor beside it as
`.<name>-wrapped`. The shim resolves `/proc/self/exe` and preserves
`argv[0]`. Use `Tool::use_installed_name` to pass the public path as `argv[0]` or
`Tool::set_vendor` to select another executable.

For Nix packages, add this flake's `install-adjacent-wrapper-hook` to
`nativeBuildInputs`. Both inputs must be executable files and the hidden
name must be free. The filesystem must support hard links, atomic rename
exchange and directory sync. After an exchange error, **do not delete the
hidden name**: it may hold the only original. [Installation and recovery](design.md#adjacent-installation)

```nix
postInstall = ''
  installAdjacentWrapper "$out/bin/my-tool" ${lib.getExe myToolAdapter}
'';
```

Multiple launchers can share a runner built with `wrap_tool!(launcher => adapter)`.
Set the runner's `argv[0]` to the name the vendor should see. Follow it
with private `--` options, the absolute public launcher path, then the
caller's arguments **starting at `argv[1]`**. The path selects its neighboring
vendor. Repeating the program name after the path adds an extra argument.
Keep each private option and its value in one word, such as `--backend=/some/bin`.
`Tool::launcher_options` exposes those options only to the adapter.

## Writing an adapter

Use `wrap_tool!` once in each wrapper. Pass `Some("my-tool")` to select a name
or `None` to use the installed filename. The startup hook captures closed
standard descriptors and the inherited `SIGPIPE` disposition before Rust
runtime initialization.

| Task | API |
| --- | --- |
| Forward the original arguments | `tool.forward()`. [Shim](../src/bin/tool-wrapper.rs) |
| Wait and relay status | `tool.supervise()`. Use `process::run_command` for a configured command, optional lease, and raw report. [Supervisor example](../examples/supervise.rs) |
| Post-process on successful completion | `Tool::run_then` with a command, optional scratch directory, and callback. |
| Inspect or rewrite response files | `response::walk` with the tool's grammar. [GNU ar example](../examples/rewrite-ar.rs) |
| Stage rewritten inputs | `InputFiles::stage` and `PreparedArgs` to retain their descriptors. [Staged input example](../examples/stage-input.rs) |
| Reserve an input for later filling | `InputFiles::reserve` returns the path and a handle. Fill it before launch. |
| Capture seekable output | Pass a clone of the [anonymous file](../src/files.rs) to `Command::stdout`. Rewind the original after exit. |
| Rewrite a regular input or generated output | `InputFiles::stage_rewrite` or `GeneratedFile::rewrite_text`. [Output error cleanup](../src/files/generated.rs) |
| Edit a producer's file in place | `files::edit_output` with the command, output path, and editor. [Archive example](../examples/normalize-ar.rs) |
| Publish a fresh file atomically | Enable `publish` and call `output::publish`. [Atomic copy example](../examples/publish-output.rs) |
| Inspect or edit an existing file | Pass a borrowed regular file to [`Artifact::file`](../src/artifact/admission.rs). Open for reading and, for edits, writing. Append mode is rejected even for inspection. Keep the [file and its flags stable](io-model.md#artifact-descriptors) through other handles. |

`stage_rewrite` and `rewrite_text` editors return `Ok(None)` to keep bytes,
`Ok(Some(bytes))` to replace them, or an error. This adapter supervises
the default command.

```rust
use std::process::ExitCode;
use tool_wrapper::wrap_tool;

fn main() -> ExitCode {
    wrap_tool!(Some("my-tool"), |tool| tool.supervise())
}
```

## Response files

Call [`response::walk`](../src/response/walker.rs) to inspect or edit
arguments in expansion order. The editor now has a named type parameter.
For an explicit grammar use `walk::<Gnu, _>`. Calls with inferred types
are unchanged.

Return `Ok(Edit::Keep)` to keep a word, `Ok(Edit::replace(bytes))` to
change it or `Ok(Edit::Stop)` to stop. For a replacement that needs
descriptor paths, stage inputs in your own `InputFiles` and return
`Ok(Edit::Replace(bytes, files))`. Only a replacement transfers files.

| Successful result | Meaning |
| --- | --- |
| `Continue(Some(args))` | A replacement supplied new arguments and any required files. An argv-only edit need not stage a file. Pass `Some(args)` to `Tool::command_prepared`. |
| `Continue(None)` | No replacement. `Tool::command_prepared(None)` uses the tool's **current** arguments, not a snapshot from the walk. |
| `Break(())` | The callback stopped the walk. The walker discarded any pending edits. |

The [GNU ar wrapper](../examples/rewrite-ar.rs) passes the completed
option to `command_prepared`. Its callback never asks to stop. A wrapper
that uses `Stop` can match `Break(())` before deciding whether to launch.

The defaults allow 15 nested files and 64 MiB of reads in total, counting
repeated includes. Use regular files whose lengths agree with EOF. Decoding
and preparation cover the whole current file before its first callback.
Malformed syntax there can prevent a stop. If the child must see the same
expansion, keep [unstaged inputs stable](io-model.md#response-files) until
it reads them, even when an ancestor was staged.

Each prepared command keeps its inputs across launches and releases them when
the command drops.
Staged slots are above stderr. The tool and its descendants need access to
the inherited `/proc/self/fd` paths.

### Diagnosing a failure

Match [response::Error](../src/response/issue.rs) before formatting it.

| Case | What failed |
| --- | --- |
| `Load` | Resolution, [regular read](io-model.md#file-reads), decoding or preparation |
| `Grammar` | Grouping, field selection, replacement validation or traversal |
| `Callback` | The editor returned its own I/O error |
| `Stage` | The encoder refused a word at a zero-based position or storage failed |

Use `path()` for the filename and `io_error()` for the original cause and
errno when available. `response::Error::into_io_error` boxes the complete
response error. Recover it with `downcast::<response::Error>()`. The outer
error retains the category. Any OS code belongs to the inner cause.

For standalone reads keep the supplied path. Match `RewriteError` on `Read`,
`Edit` or `Store` before converting it. `ReadError::into_io_error` and
`RewriteError::into_io_error` return the original I/O error when present
and box a structural read failure. `StoreError` retains the operation
(`Create`, `Write` or `Duplicate`) and cause. `reserve` has only create and
duplicate operations.
[Storage failures](io-model.md#anonymous-input-failures)

### Choosing a grammar

- `Gnu` resolves `@file` from the working directory and rejects ambiguous
  quoting and ordinary arguments edited into includes. Use `./@name` for
  a relative filename starting with `@`.
- `Syntax::FILE_RELATIVE` resolves includes from the containing file.
  Untouched includes become absolute when their parent is rewritten.
  Resolve special path syntax in `prepare_file`, such as Clang's `<CFGDIR>`.
  [Clang example](../examples/rewrite-clang-config.rs)
- `option_group` supports `--flag=value` and `--flag value` on original
  bytes. An empty word is a value. A missing operand gives
  `OptionError::MissingValue(name)`. Classifier errors retain their cause.
- A custom `next_file` supplies the decoded name, span and next offset.
  The visit precedes decoding the next field. `encode_file` preserves
  field meaning in context. Edits preserve unselected bytes. [Grammar API](../src/response.rs)

## Atomic output publishing

Use `output::publish` when the producer can write to the same basename
in a private sibling directory and the destination inode may change. Finish
all writes, including descendant writes, before returning. Keep the stage
and destination parent stable. Use `PendingOutput` without a subprocess.

Absence at reservation selects create-only rename. An existing regular
destination permits replacement. Check `outcome`, the destination, and
`cleanup` before retrying. Any rename error, including `EEXIST`, leaves
installation uncertain. Pathname recovery assumes a durably linked parent.
[Publication outcomes](design.md#deriving-staged-publication)

## Invocation semantics

Use `Tool::exec` to replace the shim at the same PID. If it returns, **return
its 127 immediately**. Hooks may already have changed the process.
Dropping the command closes each staged input directly. Standard slots
closed at startup close on ordinary exec, including after redirection.

`process::run_command` returns the raw `RunReport`. Inspect `restoration` even
on failure. The report records restoration before the command drops.
Capture destructors may change process state afterward. `into_cli_status` and
`supervise` apply the following CLI rules.

| Observation | CLI behavior |
| --- | --- |
| Setup or supervision error | Return the original error, even if cleanup failed. |
| Lease attachment or spawn error | Attempt a diagnostic and return 127. |
| Child exit | Return its code. If the wait word is zero and restoration failed, return the first restoration error. |
| Child termination by signal | Attempt to re-raise it. Return `128 + signal` if execution continues. |

`wrapper_main` uses the low byte of adapter success. Startup or adapter
error attempts a diagnostic and returns 1. `RunReport` distinguishes exit
127 from launch failure. A child hook can exit before the vendor runs.

### Before supervising

- Run single-threaded and own child reaping and blocked `SIGCHLD` consumption.
  Temporary disposition changes can discard pending notifications even on
  failed launch. Siblings may remain waitable despite inherited `SIG_IGN`
  or `SA_NOCLDWAIT`. Restoring the mask may deliver pending signals. Check
  `restoration_error()` before relying on restored state.
- Use files or concurrently drained pipes for output. Implicit stdout or
  stderr pipes give `InvalidInput` with best-effort cleanup. The supervisor
  closes implicit stdin.
- Supervision chooses the group and can share the caller's terminal group.
  Group delivery may duplicate signals. A matching observed child stop
  permits mirroring a requested stop. Stopped processes need resumption.
- Supervision waits for the direct child. Check cleanup on fatal errors.
  Descendants can outlive the wrapper and hold leases. [Signal and wait contracts](io-model.md#process-effects)

### Completion and output

`Tool::run_then` releases its scratch handle before invoking or dropping
the callback, including on setup and supervision errors. It invokes the
callback only for a zero wait word with successful restoration. Signal
propagation follows callback retirement. A child can retain its lease.

For `files::edit_output`, relative paths use the command's working directory.
Start with an absent path or a singly linked regular file. Give concurrent
invocations separate paths and keep the file and ancestors stable through
cleanup. `ProducerReturned` retains the report when the producer did not
authorize editing. Even after success, an absent output or one matching
its preflight version gives `MissingOrUnchanged`. On editor error, cleanup
attempts to unlink the output if the path still names the same singly
linked regular file. `EditFailed` carries both results. `CloseFailed`
leaves the path in place. [Direct editing](design.md#direct-editing)

See the [public API index](public-coverage.md) and
[process lifecycle proof](verification.md#process-lifecycle).

## Examples

Run these blocks in order in one shell from the repository root with
`cat`, `cp`, GNU `ar` and Clang on `PATH`. They share a temporary directory.

### Stage an input and normalize an archive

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

The example edits the archive after `ar crU`. GNU `ar` also offers
deterministic mode with `D`. [GNU ar reference](https://sourceware.org/binutils/docs/binutils/ar-cmdline.html)

For fixed flags and environment settings in a Nix package, `makeBinaryWrapper`
can generate the executable wrapper during packaging.
[Nixpkgs wrapper hooks](https://github.com/NixOS/nixpkgs/blob/master/doc/stdenv/stdenv.chapter.md)

### Rewrite nested response files

This GNU shim rewrites the first effective
`crU` to `crD` to select the vendor's deterministic mode.

```sh
install -m 755 target/release/examples/rewrite-ar "$demo/ar"
printf 'crU\n' > "$demo/operation.rsp"
printf '@operation.rsp "replayed archive.a" member\n' > "$demo/outer.rsp"
(cd "$demo" && ./ar @outer.rsp)
ar tv "$demo/replayed archive.a"
```

The Clang shim resolves nested includes from their config file. This prints `1`.

```sh
install -m 755 target/release/examples/rewrite-clang-config "$demo/clang"
ln -s "$(command -v clang)" "$demo/.clang-wrapped"
mkdir -p "$demo/config"
printf '@defines.cfg\n' > "$demo/config/root.cfg"
printf '%s\n' '-DWRAPPER_DEMO=0' > "$demo/config/defines.cfg"
printf 'WRAPPER_DEMO\n' |
  (cd "$demo" && ./clang --no-default-config --config=./config/root.cfg -E -P -x c -)
```

The shim supports explicit Unix config paths with default configs disabled.
It rejects backslash-newline continuation. [Clang comparison](../verification/tests/clang_config.py)

### Publish an archive

The [copy example](../examples/publish-output.rs) publishes a normalized GNU
archive in the same demo directory.

```sh
cargo build --locked --release --features publish --example publish-output
install -m 755 target/release/examples/publish-output "$demo/cp"
ln -s "$(command -v cp)" "$demo/.cp-wrapped"
ar crU "$demo/source.a" "$demo/member"
"$demo/cp" "$demo/source.a" "$demo/published.a"
ar tv "$demo/published.a"
```

Remove the temporary directory after the demos:

```sh
rm -r -- "$demo"
```

## Migrating existing adapters

Refresh the consumer workspace's `Cargo.lock` before a locked build.
The library's normal dependencies no longer include `memchr` or `object`.
Its tests use `object`. Other workspace members may still need either crate.

| Previous interface | Change |
| --- | --- |
| `Tool::run_command`, `tool.edit_output`, `tool.publish_output` | Call `process::run_command`, `files::edit_output` or `output::publish` with the same explicit arguments. `Tool::run_then` now releases scratch before either invoking or dropping the callback, including on wrapper errors. |
| `response::visit`, `response::rewrite` | Use [`response::walk`](#response-files). Return `Ok(Edit::Keep)` to observe a word. Return the files needed for a replacement with that edit. Handle `Break(())` separately from unchanged completion. |
| `ReadError`, `StoreError`, `RewriteError`, `LoadError`, `StageError` and `GrammarError` | Remove the error type argument. These errors retain the original `io::Error`. `FileError` still takes the type of its cause. |
| `Syntax::next` and `next_in` | Implement `next(words, source)`. The source is `None` for argv and the including file's path for its contents. File-relative grammars may be asked to encode a reference even when no edit is ultimately staged. |
| `Archive::visit_thin_paths` | Use [`visit_thin_members`](../src/archive.rs) with a callback taking `(offset, path)` and returning `Ok(ControlFlow::Continue(()))`. Each external member produces a call in physical order, including repeats. Symbol and name tables do not. Earlier calls survive an invalid tail. Collect paths locally before acting if the entire archive must be valid. |
| `Artifact::Bytes`, `Artifact::File`, `FileArtifact` | The artifact API now operates on regular files. Call `Artifact::file(&file)?` and use `size()` for the recorded length. Slice-only callers can still use the byte transforms directly. For ELF or archive edits, use a seekable file and handle I/O errors. A replacement may resize the file. |
| `Artifact::read` and `is_elf` | Borrow the artifact mutably. Reads preserve its bytes and seek position. [ELF admission](design.md#elf-sections) makes separate requests for overlapping ranges. A later request can fail independently. |
| `edit_elf_sections_with_versions` | Existing version functions still work. The predicate can now capture and consume local state. The editor calls it only for an identified header whose file version exceeds one. |
