use super::*;
use crate::files::{anonymous_input, descriptor_path};
use std::fs::{self, File};
use std::os::fd::AsRawFd;

fn response(text: &[u8]) -> File {
    anonymous_input(c"test-response", text).unwrap()
}

fn reference(file: &File) -> Argument {
    format!("@{}", descriptor_path(file)).into_bytes()
}

fn arguments(file: &[u8]) -> Arguments {
    Gnu.decode(&fs::read(OsStr::from_bytes(file)).unwrap())
        .unwrap()
}

fn replace_test_word()
-> impl FnMut(&[u8], &mut InputFiles) -> io::Result<ControlFlow<(), Option<Argument>>> {
    |word, _| {
        Ok(ControlFlow::Continue(
            (word == b"replace").then(|| b"new \"value\"".to_vec()),
        ))
    }
}

#[test]
fn inspection_requires_length_and_eof_readers_to_agree() {
    let generated = OsStr::new("/proc/sys/kernel/pid_max");
    let contents = fs::read(generated).unwrap();
    assert_ne!(contents, []);
    let mut budget = contents.len();
    assert!(read_regular(generated, &mut budget).is_err());
    assert_eq!(budget, contents.len());

    let regular = response(&contents);
    let path = descriptor_path(&regular);
    let mut short = contents.len() - 1;
    assert_eq!(
        read_regular(OsStr::new(&path), &mut short)
            .unwrap_err()
            .kind(),
        io::ErrorKind::FileTooLarge
    );
    assert_eq!(short, contents.len() - 1);
    assert_eq!(
        read_regular(OsStr::new(&path), &mut budget).unwrap(),
        contents
    );
    assert_eq!(budget, 0);
}

#[test]
fn groups_inline_and_separate_option_operands() {
    let classify = |name: &[u8], _: Option<&[u8]>| {
        Ok(match name {
            b"--output" => OptionKind::Operand,
            b"--files" => OptionKind::Files {
                separator: Some(b','),
            },
            _ => OptionKind::Plain,
        })
    };
    for (words, expected_prefix, expected_count) in [
        (
            vec![b"--output=raw\xff=a".to_vec()],
            b"--output=".as_slice(),
            1,
        ),
        (
            vec![b"--output".to_vec(), b"raw\xff=a".to_vec()],
            b"".as_slice(),
            2,
        ),
    ] {
        let group = option_group(&words, classify).unwrap();
        assert_eq!(
            (group.prefix, group.words),
            (expected_prefix, expected_count)
        );
        let Kind::Word(option) = group.kind else {
            panic!("expected an operand")
        };
        assert_eq!(option.name, b"--output");
        assert_eq!(option.value, b"raw\xff=a");
        assert_eq!(option.words, words);
    }

    let words = [b"--unknown=value".to_vec(), b"untouched".to_vec()];
    let group = option_group(&words, classify).unwrap();
    let Kind::Word(option) = group.kind else {
        panic!("expected a plain word")
    };
    assert_eq!(option.value, words[0]);
    assert_eq!(group.words, 1);

    let words = [b"--files=one,two".to_vec()];
    let group = option_group(&words, classify).unwrap();
    assert!(matches!(
        group.kind,
        Kind::Files {
            paths: b"one,two",
            separator: Some(b',')
        }
    ));
    assert_eq!(group.prefix, b"--files=");
    assert!(option_group(&[b"--output".to_vec()], classify).is_err());

    let words = [b"--probe".to_vec(), b"next".to_vec()];
    let result = option_group(&words, |name, next| {
        assert_eq!(name, b"--probe");
        assert_eq!(next, Some(b"next".as_slice()));
        Err(io::Error::other("classifier failed"))
    });
    assert_eq!(result.err().unwrap().to_string(), "classifier failed");
}

#[test]
fn replays_changed_ancestors_and_keeps_sibling_files() {
    let inner = response(b"replace 'opaque # value' raw-\xff");
    let sibling = response(b"unchanged");
    let inner_arg = reference(&inner);
    let sibling_arg = reference(&sibling);
    let outer = response(&[&inner_arg[..], b" ", &sibling_arg].concat());
    let args = vec![b"before".to_vec(), reference(&outer), b"after".to_vec()];
    let mut visited = Vec::new();
    visit(&args, Gnu, Limits::default(), |word| {
        visited.push(word.to_vec());
    })
    .unwrap();
    assert_eq!(
        visited,
        [
            b"before".as_slice(),
            b"replace",
            b"opaque # value",
            b"raw-\xff",
            b"unchanged",
            b"after"
        ]
    );

    let prepared = rewrite_until(&args, Gnu, Limits::default(), replace_test_word())
        .unwrap()
        .unwrap();
    let replayed = &prepared.args;
    assert_eq!((&replayed[0], &replayed[2]), (&args[0], &args[2]));
    assert_ne!(replayed[1], args[1]);
    let outer_words = arguments(replayed[1].strip_prefix(b"@").unwrap());
    assert_eq!(outer_words[1], sibling_arg);
    assert_ne!(outer_words[0], inner_arg);
    assert_eq!(
        arguments(outer_words[0].strip_prefix(b"@").unwrap()),
        [b"new \"value\"".as_slice(), b"opaque # value", b"raw-\xff"]
    );
    assert_eq!(arguments(descriptor_path(&inner).as_bytes())[0], b"replace");
}

#[test]
fn preserves_list_separators_and_untouched_paths() {
    let inner = response(b"replace");
    let sibling = response(b"unchanged");
    let sibling_path = descriptor_path(&sibling);
    let paths = format!(",{sibling_path},,{},,", descriptor_path(&inner));
    let mut walker = Walker {
        syntax: Gnu,
        replay: true,
        limits: Limits::default(),
        edit: replace_test_word(),
        files: InputFiles::default(),
    };
    let (replayed, edited) = walker
        .walk_paths(paths.as_bytes(), Some(b','), None, 1, &mut false)
        .unwrap()
        .unwrap();
    assert!(edited);
    let paths: Vec<_> = replayed.split(|&b| b == b',').collect();
    assert_eq!(&paths[..3], &[b"".as_slice(), sibling_path.as_bytes(), b""]);
    assert_eq!(&paths[4..], &[b"".as_slice(), b""]);
    assert_eq!(arguments(paths[3]), [b"new \"value\"".as_slice()]);
}

#[test]
fn rewrite_reports_inspection_and_edit_errors() {
    let inner = response(b"replace");
    let args = [reference(&inner)];
    let no_bytes = Limits {
        bytes: 0,
        ..Limits::default()
    };
    let error = rewrite_until(&args, Gnu, no_bytes, replace_test_word())
        .err()
        .unwrap();
    assert_eq!(error.kind(), io::ErrorKind::FileTooLarge);
    assert!(error.to_string().contains(&descriptor_path(&inner)));
    let error = rewrite(&args, Gnu, Limits::default(), |_, _| {
        Err(io::Error::other("edit failed"))
    })
    .err()
    .unwrap();
    assert_eq!(error.to_string(), "edit failed");
    let malformed = response(br#""ambiguous\q""#);
    let malformed_args = [b"replace".to_vec(), reference(&malformed)];
    let no_files = Limits {
        depth: 0,
        ..Limits::default()
    };
    let error = visit(&malformed_args, Gnu, no_files, |_| {}).unwrap_err();
    assert!(
        error
            .to_string()
            .contains("options files are nested too deeply")
    );
    let error = rewrite_until(&malformed_args, Gnu, Limits::default(), replace_test_word())
        .err()
        .unwrap();
    assert_eq!(error.kind(), io::ErrorKind::InvalidData);

    let unchanged = rewrite(&args, Gnu, Limits::default(), |_, _| Ok(None)).unwrap();
    assert!(unchanged.is_none());

    let error = rewrite(&args, Gnu, Limits::default(), |_, _| Ok(Some(vec![0])))
        .err()
        .unwrap();
    assert_eq!(error.kind(), io::ErrorKind::InvalidData);
}

#[test]
fn replacements_keep_their_word_role_in_argv_and_response_files() {
    let inner = response(b"replace");
    for (args, nested) in [([b"replace".to_vec()], false), ([reference(&inner)], true)] {
        for (word, diagnostic) in [
            (b"@candidate".as_slice(), "expanded as a response file"),
            (b"x\0y".as_slice(), "contains a NUL byte"),
        ] {
            let mut staged = None;
            let error = rewrite(&args, Gnu, Limits::default(), |_, files| {
                staged = Some(files.stage(c"invalid-replacement-test", word)?);
                Ok(Some(word.to_vec()))
            })
            .err()
            .unwrap();
            assert_eq!(error.kind(), io::ErrorKind::InvalidData);
            assert!(error.to_string().contains(diagnostic), "{error}");
            assert_eq!(error.to_string().starts_with("response file "), nested);
            let path = staged.unwrap();
            let link = fs::read_link(OsStr::from_bytes(&path)).ok();
            assert!(!link.is_some_and(|link| {
                link.as_os_str()
                    .as_bytes()
                    .starts_with(b"/memfd:invalid-replacement-test")
            }));
        }
        for word in [b"@".as_slice(), b"./@candidate"] {
            let prepared = rewrite(&args, Gnu, Limits::default(), |_, _| {
                Ok(Some(word.to_vec()))
            })
            .unwrap()
            .unwrap();
            let words = if nested {
                arguments(prepared.args[0].strip_prefix(b"@").unwrap())
            } else {
                prepared.args
            };
            assert_eq!(words, [word.to_vec()]);
        }
    }
}

#[test]
fn discards_inputs_staged_by_rejected_edits() {
    let args = [b"drop".to_vec(), b"keep".to_vec()];
    let prepared = rewrite(&args, Gnu, Limits::default(), |word, files| {
        let path = files.stage(c"tentative-edit", word)?;
        Ok((word == b"keep").then_some(path))
    })
    .unwrap()
    .unwrap();
    assert_eq!(prepared.args[0], args[0]);
    assert_eq!(
        fs::read(OsStr::from_bytes(&prepared.args[1])).unwrap(),
        b"keep"
    );
    assert_eq!(prepared.inputs.len(), 1);
}

#[test]
fn break_in_nested_file_discards_edits_and_stops_traversal() {
    let files = response(b"edit stop unexpected");
    let args = [b"edit".to_vec(), reference(&files), b"unexpected".to_vec()];
    let visited = visit_until(&args, Gnu, Limits::default(), |word| match word {
        b"edit" => ControlFlow::Continue(()),
        b"stop" => ControlFlow::Break(()),
        _ => panic!("visited a word after break"),
    })
    .unwrap();
    assert!(visited.is_break());

    let mut staged = Vec::new();
    let prepared = rewrite_until(&args, Gnu, Limits::default(), |word, files| match word {
        b"edit" => {
            let path = files.stage(c"discard-on-break", b"replacement")?;
            staged.push(path.clone());
            Ok(ControlFlow::Continue(Some(path)))
        }
        b"stop" => Ok(ControlFlow::Break(())),
        _ => panic!("visited a word after break"),
    })
    .unwrap();
    assert!(prepared.is_none());
    assert_eq!(staged.len(), 2);
    for path in staged {
        let link = fs::read_link(OsStr::from_bytes(&path)).ok();
        assert!(!link.is_some_and(|link| link.to_string_lossy().contains("discard-on-break")));
    }
}

#[test]
fn gnu_quotes_round_trip_byte_words() {
    let words = Gnu
        .decode(b"empty=\"\" '' a\x0bb 'raw-\xff' \"\\$\\\"\"")
        .unwrap();
    assert_eq!(
        words,
        [b"empty=".as_slice(), b"", b"a", b"b", b"raw-\xff", b"$\""]
    );
    assert_eq!(Gnu.decode(&Gnu.encode(&words)).unwrap(), words);
    assert!(Gnu.decode(br"'escaped\quote'").is_err());
}

struct FileRelative(Option<u8>);

impl Syntax for FileRelative {
    type Word<'a> = &'a [u8];

    const STAGED_NAME: &'static CStr = c"relative-response";
    const FILE_RELATIVE: bool = true;

    fn next<'a>(&self, words: &'a [Argument]) -> io::Result<Group<'a, Self::Word<'a>>> {
        Gnu.next(words)
    }

    fn next_in<'a>(
        &self,
        words: &'a [Argument],
        source: Option<&Path>,
    ) -> io::Result<Group<'a, Self::Word<'a>>> {
        let mut group = self.next(words)?;
        if source.is_some()
            && let Kind::Files { separator, .. } = &mut group.kind
        {
            *separator = self.0;
        }
        Ok(group)
    }

    fn decode(&self, contents: &[u8]) -> io::Result<Arguments> {
        Gnu.decode(contents)
    }

    fn encode(&self, words: &[Argument]) -> Vec<u8> {
        Gnu.encode(words)
    }
}

#[test]
fn rebases_unchanged_relative_includes_only_when_replaying_an_edit() {
    let changed = response(b"replace");
    let unchanged = response(b"untouched");
    let unchanged_path = descriptor_path(&unchanged);
    let root = response(format!("@{} @{}", changed.as_raw_fd(), unchanged.as_raw_fd()).as_bytes());
    let args = [reference(&root)];
    assert!(
        rewrite(&args, FileRelative(None), Limits::default(), |_, _| Ok(
            None
        ))
        .unwrap()
        .is_none()
    );
    let prepared = rewrite_until(
        &args,
        FileRelative(None),
        Limits::default(),
        replace_test_word(),
    )
    .unwrap()
    .unwrap();
    let staged_words = arguments(&prepared.args[0][1..]);
    assert_eq!(staged_words[1][1..], *unchanged_path.as_bytes());
    assert_eq!(
        arguments(&staged_words[0][1..]),
        [b"new \"value\"".as_slice()]
    );
}

#[test]
fn validates_relative_list_rebases_only_when_replaying() -> io::Result<()> {
    let directory = tempfile::Builder::new().prefix("response,").tempdir()?;
    let path = directory.path().join("root");
    fs::write(&path, b"@leaf replace stop")?;
    fs::write(directory.path().join("leaf"), b"leaf")?;
    let args = [[b"@", path.as_os_str().as_bytes()].concat()];
    let syntax = || FileRelative(Some(b','));
    let edit = |word: &[u8]| (word == b"replace").then(|| b"edited".to_vec());

    assert!(rewrite(&args, syntax(), Limits::default(), |_, _| Ok(None))?.is_none());
    let error = rewrite(&args, syntax(), Limits::default(), |word, _| Ok(edit(word)))
        .err()
        .unwrap();
    assert_eq!(error.kind(), io::ErrorKind::InvalidData);
    assert!(error.to_string().contains("cannot preserve the path"));
    let stopped = rewrite_until(&args, syntax(), Limits::default(), |word, _| {
        Ok(if word == b"stop" {
            ControlFlow::Break(())
        } else {
            ControlFlow::Continue(edit(word))
        })
    })?;
    assert!(stopped.is_none());
    assert!(
        rewrite(&args, syntax(), Limits::default(), |word, _| {
            Ok((word == b"leaf").then(|| b"edited".to_vec()))
        })?
        .is_some()
    );
    Ok(())
}
