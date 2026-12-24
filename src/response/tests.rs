use super::*;
use crate::files::{ReadError, anonymous_file, descriptor_path, read_regular};
use std::fs::{self, File};
use std::os::fd::AsRawFd;

fn response(text: &[u8]) -> File {
    use std::os::unix::fs::FileExt;
    let file = anonymous_file(c"test-response").unwrap();
    file.write_all_at(text, 0).unwrap();
    file
}

fn reference(file: &File) -> Argument {
    format!("@{}", descriptor_path(file)).into_bytes()
}

fn arguments(file: &[u8]) -> Arguments {
    Gnu.decode(&fs::read(OsStr::from_bytes(file)).unwrap())
        .unwrap()
}

fn included_args(reference: &[u8]) -> Arguments {
    arguments(reference.strip_prefix(b"@").unwrap())
}

fn visited_words(
    args: &[Argument],
    syntax: impl for<'a> Syntax<Word<'a> = &'a [u8]>,
) -> Result<Arguments, Error> {
    let mut words = Arguments::new();
    let _ = walk(args, syntax, Limits::default(), |word| {
        words.push(word.to_vec());
        Ok(Edit::Keep)
    })?;
    Ok(words)
}

fn replace_test_word(
    args: &[Argument],
    syntax: impl for<'a> Syntax<Word<'a> = &'a [u8]>,
    limits: Limits,
) -> Result<Option<PreparedArgs>, Error> {
    walk(args, syntax, limits, |word| {
        Ok(if word == b"replace" {
            Edit::replace(b"new \"value\"".to_vec())
        } else {
            Edit::Keep
        })
    })
    .map(|result| result.continue_value().unwrap())
}

#[test]
fn inspection_requires_length_and_eof_readers_to_agree() {
    let generated = OsStr::new("/proc/sys/kernel/pid_max");
    let contents = fs::read(generated).unwrap();
    assert_ne!(contents, []);
    let mut budget = contents.len();
    assert!(matches!(
        read_regular(generated, &mut budget),
        Err(ReadError::LengthMismatch {
            measured: 0,
            collected: 1
        })
    ));
    assert_eq!(budget, contents.len());

    let regular = response(&contents);
    let path = descriptor_path(&regular);
    let mut short = contents.len() - 1;
    let error = read_regular(OsStr::new(&path), &mut short).unwrap_err();
    assert_eq!(error.kind(), io::ErrorKind::FileTooLarge);
    assert!(matches!(error,ReadError::TooLarge {measured,remaining}
        if measured == contents.len() as u64 && remaining == short));
    assert_eq!(short, contents.len() - 1);
    assert_eq!(
        read_regular(OsStr::new(&path), &mut budget).unwrap(),
        contents
    );
    assert_eq!(budget, 0);
}

#[test]
fn repeated_includes_spend_bytes_but_start_at_the_same_depth() {
    let leaf = response(b"word");
    let index = reference(&leaf);
    let nested = response(&index);
    let args = [reference(&nested), reference(&nested)];
    let bytes = 2 * (index.len() + b"word".len());

    let mut seen = 0;
    let _ = walk(&args, Gnu, Limits { depth: 2, bytes }, |word| {
        assert_eq!(word, b"word");
        seen += 1;
        Ok(Edit::Keep)
    })
    .unwrap();
    assert_eq!(seen, 2);

    let mut seen = 0;
    let error = walk(
        &args,
        Gnu,
        Limits {
            depth: 2,
            bytes: bytes - 1,
        },
        |_| {
            seen += 1;
            Ok(Edit::Keep)
        },
    )
    .err()
    .unwrap();
    assert_eq!(error.kind(), io::ErrorKind::FileTooLarge);
    assert!(matches!(
        &error,
        Error::Load(FileError {
            source: LoadError::Read(ReadError::TooLarge {
                measured: 4,
                remaining: 3
            }),
            ..
        })
    ));
    assert!(error.io_error().is_none());
    assert_eq!(seen, 1);

    let error = walk(&args, Gnu, Limits { depth: 1, bytes }, |_| {
        panic!("visited beyond the depth limit")
    })
    .err()
    .unwrap();
    assert!(error.to_string().contains("nested too deeply"));
}

#[test]
fn refusal_names_the_first_unencodable_child_occurrence() {
    struct RejectSecond(std::cell::Cell<usize>);

    impl Syntax for RejectSecond {
        type Word<'a> = &'a [u8];
        const STAGED_NAME: &'static CStr = Gnu::STAGED_NAME;

        fn next<'a>(
            &self,
            words: &'a [Argument],
            source: Option<&Path>,
        ) -> io::Result<Group<'a, Self::Word<'a>>> {
            Gnu.next(words, source)
        }

        fn decode(&self, input: &[u8]) -> io::Result<Arguments> {
            Gnu.decode(input)
        }

        fn can_encode(&self, word: &[u8]) -> bool {
            assert_eq!(word, b"same");
            let i = self.0.get();
            self.0.set(i + 1);
            assert!(i < 2);
            i == 0
        }

        fn encode(&self, _: &[Argument]) -> Vec<u8> {
            unreachable!("one refusal precludes encoding")
        }
    }

    let input = response(b"replace same same");
    let error = walk(
        &[reference(&input)],
        RejectSecond(std::cell::Cell::new(0)),
        Limits::default(),
        |w| {
            Ok(if w == b"replace" {
                Edit::replace(b"same".to_vec())
            } else {
                Edit::Keep
            })
        },
    );
    let error = error.err().unwrap();
    assert_eq!(
        error.path().unwrap().as_os_str().as_bytes(),
        descriptor_path(&input).as_bytes()
    );
    assert!(matches!(
        error,
        Error::Stage(FileError {
            source: StageError::Word(1),
            ..
        })
    ));
}

#[test]
fn rejects_invalid_group_sizes_after_a_valid_word() {
    struct GroupSize(usize);

    impl Syntax for GroupSize {
        type Word<'a> = &'a [u8];
        const STAGED_NAME: &'static CStr = Gnu::STAGED_NAME;

        fn next<'a>(
            &self,
            words: &'a [Argument],
            source: Option<&Path>,
        ) -> io::Result<Group<'a, Self::Word<'a>>> {
            let mut group = Gnu.next(words, source)?;
            if words[0] == b"invalid" {
                group.words = self.0;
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

    for size in [0, 2, usize::MAX] {
        let args = [b"valid".to_vec(), b"invalid".to_vec()];
        let mut visited = Vec::new();
        let error = walk(&args, GroupSize(size), Limits::default(), |word| {
            visited.push(word.to_vec());
            Ok(Edit::Keep)
        })
        .err()
        .unwrap();
        assert_eq!(visited, [b"valid"]);
        assert_eq!(error.to_string(), "invalid response-file argument group");
    }
}

#[test]
fn first_argv_edit_keeps_both_sides_and_moves_the_replacement() {
    let original = [b"left".to_vec(), vec![0xff], b"right".to_vec()];
    for index in 0..original.len() {
        let mut replacement = Some(b"edited".to_vec());
        let allocation = replacement.as_ref().unwrap().as_ptr();
        let result = walk(&original, Gnu, Limits::default(), |word| {
            Ok(if word == original[index] {
                assert_eq!(word.as_ptr(), original[index].as_ptr());
                Edit::replace(replacement.take().unwrap())
            } else {
                Edit::Keep
            })
        })
        .unwrap()
        .continue_value()
        .flatten()
        .unwrap();
        let mut expected = original.clone();
        expected[index] = b"edited".to_vec();
        assert_eq!(result.args, expected);
        assert_eq!(result.args[index].as_ptr(), allocation);
    }
}

#[test]
fn edits_the_last_slot_of_each_group_of_equal_words() {
    struct Pairs;

    impl Syntax for Pairs {
        type Word<'a> = &'a [u8];
        const STAGED_NAME: &'static CStr = Gnu::STAGED_NAME;

        fn next<'a>(
            &self,
            words: &'a [Argument],
            source: Option<&Path>,
        ) -> io::Result<Group<'a, Self::Word<'a>>> {
            let mut group = Gnu.next(&words[1..], source)?;
            group.words = 2;
            Ok(group)
        }

        fn decode(&self, contents: &[u8]) -> io::Result<Arguments> {
            Gnu.decode(contents)
        }

        fn encode(&self, words: &[Argument]) -> Vec<u8> {
            Gnu.encode(words)
        }
    }

    let args = [(); 4].map(|_| b"same".to_vec());
    let mut replacements = [b"first".as_slice(), b"second"].into_iter();
    let rewritten = walk(&args, Pairs, Limits::default(), |word| {
        assert_eq!(word, b"same");
        Ok(Edit::replace(replacements.next().unwrap().to_vec()))
    })
    .unwrap()
    .continue_value()
    .flatten()
    .unwrap();
    assert_eq!(
        rewritten.args,
        [b"same".as_slice(), b"first", b"same", b"second"]
    );
}

#[test]
fn groups_inline_and_separate_option_operands() {
    let classify = |name: &[u8], _: Option<&[u8]>| -> Result<_, ()> {
        Ok(match name {
            b"--output" => OptionKind::Operand,
            b"--files" => OptionKind::Files {
                separator: Some(b','),
            },
            _ => OptionKind::Plain,
        })
    };
    let inline = [b"--output=raw\xff=a".to_vec()];
    let separate = [b"--output".to_vec(), b"raw\xff=a".to_vec()];
    for (words, expected_prefix, expected_count) in [
        (inline.as_slice(), b"--output=".as_slice(), 1),
        (separate.as_slice(), b"".as_slice(), 2),
    ] {
        let group = option_group(words, classify).unwrap();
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
    assert!(matches!(
        option_group::<()>(&[], |_, _| panic!("no word")),
        Err(OptionError::Empty)
    ));
    for name in [b"--output".as_slice(), b"bad-\xff", b""] {
        let input = [name.to_vec()];
        assert!(matches!(
            option_group(&input, |_, _| Ok::<_, ()>(OptionKind::Operand)),
            Err(OptionError::MissingValue(missing)) if missing == name
        ));
    }

    for (word, tail, expected) in [
        ("--probe", "next", Some("next")),
        ("--probe", "", Some("")),
        ("--probe=", "next", None),
    ] {
        let words = [word.as_bytes().to_vec(), tail.as_bytes().to_vec()];
        let result = option_group(&words, |name, next| {
            assert_eq!(name, b"--probe");
            assert_eq!(next, expected.map(str::as_bytes));
            Err(io::Error::other("classifier failed"))
        });
        assert!(
            matches!(result, Err(OptionError::Classify(e)) if e.to_string() == "classifier failed")
        );
    }
}

#[test]
fn replays_changed_ancestors_and_keeps_sibling_files() -> Result<(), Box<dyn std::error::Error>> {
    let inner = response(b"replace 'opaque # value' raw-\xff");
    let sibling = response(b"unchanged");
    let inner_arg = reference(&inner);
    let sibling_arg = reference(&sibling);
    let outer = response(&[&inner_arg[..], b" ", &sibling_arg].concat());
    let args = vec![b"before".to_vec(), reference(&outer), b"after".to_vec()];
    assert_eq!(
        visited_words(&args, Gnu)?,
        [
            b"before".as_slice(),
            b"replace",
            b"opaque # value",
            b"raw-\xff",
            b"unchanged",
            b"after"
        ]
    );

    let prepared = replace_test_word(&args, Gnu, Limits::default())?.unwrap();
    let replayed = &prepared.args;
    assert_eq!((&replayed[0], &replayed[2]), (&args[0], &args[2]));
    assert_ne!(replayed[1], args[1]);
    let outer_words = included_args(&replayed[1]);
    assert_eq!(outer_words[1], sibling_arg);
    assert_ne!(outer_words[0], inner_arg);
    assert_eq!(
        included_args(&outer_words[0]),
        [b"new \"value\"".as_slice(), b"opaque # value", b"raw-\xff"]
    );
    assert_eq!(arguments(descriptor_path(&inner).as_bytes())[0], b"replace");
    Ok(())
}

#[test]
fn repeated_gnu_includes_keep_each_rewritten_image() -> Result<(), Box<dyn std::error::Error>> {
    let input = response(b"edit '' unchanged");
    let include = reference(&input);
    let expected = [b"first \"argument".as_slice(), b"second-\xff"];
    // One spelling, three independent decisions. User files occupy slots in
    // the same owner list as the response files, before their stages.
    let mut edits = [Some(expected[0]), None, Some(expected[1])].into_iter();
    let mut attachments = Vec::new();
    let prepared = walk(
        &[include.clone(), include.clone(), include.clone()],
        Gnu,
        Limits::default(),
        |word| {
            if word != b"edit" {
                return Ok(Edit::Keep);
            }
            let Some(value) = edits.next().unwrap() else {
                return Ok(Edit::Keep);
            };
            let mut files = InputFiles::default();
            attachments.push(files.stage(c"attachment", value).map_err(|e| e.source)?);
            Ok(Edit::Replace(value.to_vec(), files))
        },
    )?
    .continue_value()
    .flatten()
    .unwrap();
    assert!(edits.next().is_none());
    assert_eq!(prepared.inputs.len(), 4);
    assert_eq!(prepared.args[1], include);
    assert_eq!(
        included_args(&prepared.args[1]),
        [b"edit".as_slice(), b"", b"unchanged"]
    );
    drop(input);
    for (i, expected) in expected.into_iter().enumerate() {
        let owners = &prepared.inputs.0[2 * i..];
        assert_eq!(attachments[i], descriptor_path(&owners[0]).as_bytes());
        let arg = &prepared.args[2 * i];
        assert_eq!(*arg, reference(&owners[1]));
        assert_eq!(included_args(arg), [expected, b"", b"unchanged"]);
    }
    Ok(())
}

#[test]
fn rewrite_reports_inspection_and_edit_errors() {
    let inner = response(b"replace");
    let args = [reference(&inner)];
    let no_bytes = Limits {
        bytes: 0,
        ..Limits::default()
    };
    let error = replace_test_word(&args, Gnu, no_bytes).err().unwrap();
    assert_eq!(error.kind(), io::ErrorKind::FileTooLarge);
    assert!(error.to_string().contains(&descriptor_path(&inner)));
    let error = walk(&args, Gnu, Limits::default(), |_| {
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
    let error = walk(&malformed_args, Gnu, no_files, |_| Ok(Edit::Keep))
        .err()
        .unwrap();
    assert!(
        error
            .to_string()
            .contains("options files are nested too deeply")
    );
    let error = replace_test_word(&malformed_args, Gnu, Limits::default())
        .err()
        .unwrap();
    assert_eq!(error.kind(), io::ErrorKind::InvalidData);

    let unchanged = walk(&args, Gnu, Limits::default(), |_| Ok(Edit::Keep)).unwrap();
    assert!(matches!(unchanged, ControlFlow::Continue(None)));

    let error = walk(&args, Gnu, Limits::default(), |_| {
        Ok(Edit::replace(vec![0]))
    })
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
            let error = walk(&args, Gnu, Limits::default(), |_| {
                let mut files = InputFiles::default();
                staged = Some(
                    files
                        .stage(c"invalid-replacement-test", word)
                        .map_err(|e| e.source)?,
                );
                Ok(Edit::Replace(word.to_vec(), files))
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
            let prepared = walk(&args, Gnu, Limits::default(), |_| {
                Ok(Edit::replace(word.to_vec()))
            })
            .unwrap()
            .continue_value()
            .flatten()
            .unwrap();
            let words = if nested {
                included_args(&prepared.args[0])
            } else {
                prepared.args
            };
            assert_eq!(words, [word.to_vec()]);
        }
    }
}

#[test]
fn keep_leaves_the_word_and_transfers_no_inputs() {
    let args = [b"drop".to_vec(), b"keep".to_vec()];
    let prepared = walk(&args, Gnu, Limits::default(), |word| {
        let mut files = InputFiles::default();
        let path = files.stage(c"tentative-edit", word).map_err(|e| e.source)?;
        Ok(if word == b"keep" {
            Edit::Replace(path, files)
        } else {
            Edit::Keep
        })
    })
    .unwrap()
    .continue_value()
    .flatten()
    .unwrap();
    assert_eq!(prepared.args[0], args[0]);
    assert_eq!(
        fs::read(OsStr::from_bytes(&prepared.args[1])).unwrap(),
        b"keep"
    );
    assert_eq!(prepared.inputs.len(), 1);
}

#[test]
fn each_replacement_retains_its_own_staged_inputs() -> Result<(), Box<dyn std::error::Error>> {
    let args = [b"first".to_vec(), b"second".to_vec()];
    let prepared = walk(&args, Gnu, Limits::default(), |word| {
        let mut files = InputFiles::default();
        files
            .stage(c"retained-edit", word)
            .map_err(|e| e.source)
            .map(|path| Edit::Replace(path, files))
    })?
    .continue_value()
    .flatten()
    .unwrap();

    assert_eq!(prepared.args.len(), args.len());
    for (path, expected) in prepared.args.iter().zip(&args) {
        assert_eq!(&fs::read(OsStr::from_bytes(path))?, expected);
    }
    Ok(())
}

#[test]
fn break_in_nested_file_discards_edits_and_stops_traversal() {
    let files = response(b"edit stop unexpected");
    let args = [b"edit".to_vec(), reference(&files), b"unexpected".to_vec()];
    let visited = walk(&args, Gnu, Limits::default(), |word| match word {
        b"edit" => Ok(Edit::Keep),
        b"stop" => Ok(Edit::Stop),
        _ => panic!("visited a word after break"),
    })
    .unwrap();
    assert!(visited.is_break());

    let mut staged = Vec::new();
    let prepared = walk(&args, Gnu, Limits::default(), |word| match word {
        b"edit" => {
            let mut files = InputFiles::default();
            let path = files
                .stage(c"discard-on-break", b"replacement")
                .map_err(|e| e.source)?;
            staged.push(path.clone());
            Ok(Edit::Replace(path, files))
        }
        b"stop" => Ok(Edit::Stop),
        _ => panic!("visited a word after break"),
    })
    .unwrap();
    assert!(prepared.is_break());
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
    let encoded = Gnu.encode(&words);
    assert_eq!(
        encoded,
        b"\"empty=\"\n\"\"\n\"a\"\n\"b\"\n\"raw-\xff\"\n\"$\\\"\"\n"
    );
    assert_eq!(Gnu.decode(&encoded).unwrap(), words);
    assert!(Gnu.decode(br"'escaped\quote'").is_err());
}

struct FileRelative(Option<u8>);

impl Syntax for FileRelative {
    type Word<'a> = &'a [u8];

    const STAGED_NAME: &'static CStr = c"relative-response";
    const FILE_RELATIVE: bool = true;

    fn next<'a>(
        &self,
        words: &'a [Argument],
        source: Option<&Path>,
    ) -> io::Result<Group<'a, Self::Word<'a>>> {
        let mut group = Gnu.next(words, source)?;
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
fn replay_paths_follow_each_occurrence_and_edit() -> Result<(), Error> {
    let left = response(b"left");
    let right = response(b"right");
    let paths = [descriptor_path(&left), right.as_raw_fd().to_string()];
    let targets = [&left, &right, &left, &right];
    let original = [b"left".as_slice(), b"right", b"left", b"right"];
    // A byte-identical replacement still creates its own image.
    let edited = [b"left".as_slice(), b"new \"value\"", b"third", b"fourth"];
    for separator in [None, Some(b',')] {
        let references = |paths: &[String]| {
            if separator.is_some() {
                vec![format!("@,{},,", paths.join(",,")).into_bytes()]
            } else {
                paths
                    .iter()
                    .map(|path| format!("@{path}").into_bytes())
                    .collect()
            }
        };
        let parent = response(&Gnu.encode(&references(&[paths.clone(), paths.clone()].concat())));
        for mask in 0u8..16 {
            let replaces = |i: usize| mask & (1 << i) != 0;
            let mut calls = 0;
            let result = walk(
                &[reference(&parent)],
                FileRelative(separator),
                Limits::default(),
                |word| {
                    let i = calls;
                    calls += 1;
                    assert_eq!(word, original[i]);
                    Ok(if replaces(i) {
                        Edit::replace(edited[i].to_vec())
                    } else {
                        Edit::Keep
                    })
                },
            )?
            .continue_value()
            .unwrap();
            assert_eq!(calls, 4);
            assert_eq!(result.is_some(), mask != 0);
            if let Some(prepared) = result {
                let (outer, images) = prepared.inputs.0.split_last().unwrap();
                assert_eq!(images.len(), mask.count_ones() as usize);
                assert_eq!(prepared.args, [reference(outer)]);
                let mut images = images.iter();
                let expected = std::array::from_fn::<_, 4, _>(|i| {
                    if !replaces(i) {
                        return descriptor_path(targets[i]);
                    }
                    let path = descriptor_path(images.next().unwrap());
                    assert_eq!(arguments(path.as_bytes()), [edited[i]]);
                    path
                });
                assert_eq!(included_args(&prepared.args[0]), references(&expected));
            }
        }
    }
    Ok(())
}

#[test]
fn include_failures_do_not_blame_the_parent() -> io::Result<()> {
    let dir = tempfile::tempdir()?;
    let root = dir.path().join("root");
    let leaf = dir.path().join("leaf");
    fs::write(&root, b"@leaf")?;
    let args = [[b"@", root.as_os_str().as_bytes()].concat()];
    let syntax = || FileRelative(Some(b'/'));
    for (depth, target) in [(0, &root), (1, &leaf)] {
        let limits = Limits {
            depth,
            ..Limits::default()
        };
        let error = walk(&args, syntax(), limits, |_| unreachable!())
            .err()
            .unwrap();
        assert!(matches!(error, Error::Grammar((_, GrammarError::Depth))));
        assert_eq!(error.path(), Some(target.as_path()));
    }

    // The field can spell "leaf", but not the slashes of a staged path.
    fs::write(leaf, b"replace")?;
    let error = replace_test_word(&args, syntax(), Limits::default())
        .err()
        .unwrap();
    assert!(matches!(
        error,
        Error::Grammar((None, GrammarError::InvalidPath))
    ));
    assert_eq!(error.path(), None);
    Ok(())
}

#[test]
fn validates_relative_list_rebases_only_when_replaying() -> Result<(), Box<dyn std::error::Error>> {
    let directory = tempfile::Builder::new().prefix("response,").tempdir()?;
    let path = directory.path().join("root");
    fs::write(&path, b"@leaf replace stop")?;
    fs::write(directory.path().join("leaf"), b"leaf")?;
    let args = [[b"@", path.as_os_str().as_bytes()].concat()];
    let syntax = || FileRelative(Some(b','));
    let edit = |word: &[u8]| {
        if word == b"replace" {
            Edit::replace(b"edited".to_vec())
        } else {
            Edit::Keep
        }
    };

    assert!(matches!(
        walk(&args, syntax(), Limits::default(), |_| Ok(Edit::Keep))?,
        ControlFlow::Continue(None)
    ));
    let error = walk(&args, syntax(), Limits::default(), |word| Ok(edit(word)))
        .err()
        .unwrap();
    assert_eq!(error.kind(), io::ErrorKind::InvalidData);
    assert!(matches!(
        error,
        Error::Grammar((_, GrammarError::InvalidRebase))
    ));
    assert_eq!(error.path(), Some(path.as_path()));
    assert!(error.to_string().contains("cannot preserve the path"));
    let stopped = walk(&args, syntax(), Limits::default(), |word| {
        Ok(if word == b"stop" {
            Edit::Stop
        } else {
            edit(word)
        })
    })?;
    assert!(stopped.is_break());
    assert!(
        walk(&args, syntax(), Limits::default(), |word| {
            Ok(if word == b"leaf" {
                Edit::replace(b"edited".to_vec())
            } else {
                Edit::Keep
            })
        })?
        .continue_value()
        .flatten()
        .is_some()
    );
    Ok(())
}

#[test]
fn nested_gnu_walks_match_the_depth_first_prefix_at_every_stop()
-> Result<(), Box<dyn std::error::Error>> {
    // The oracle lists effective words directly. The walker sees only byte argv
    // and real files, including repeated reads of one shared descendant.
    let leaf = response(b"\"\" \"\xff\"");
    let mut branch = vec![b"before".to_vec(), reference(&leaf), b"after".to_vec()];
    let first = response(&Gnu.encode(&branch));
    branch.reverse();
    let last = response(&Gnu.encode(&branch));
    let empty = response(b"");
    let malformed = response(b"bad\0file");
    let cases: [(Argument, Option<&[&[u8]]>); 5] = [
        (b"arg".to_vec(), Some(&[b"arg"])),
        (reference(&empty), Some(&[])),
        (
            reference(&first),
            Some(&[b"before", b"", b"\xff", b"after"]),
        ),
        (reference(&last), Some(&[b"after", b"", b"\xff", b"before"])),
        (reference(&malformed), None),
    ];
    for (a, first_words) in &cases {
        for (b, second_words) in &cases {
            let args = [a.clone(), b.clone(), b"tail".to_vec()];
            let groups = [*first_words, *second_words, Some(&[b"tail".as_slice()][..])];
            let complete = groups.iter().all(Option::is_some);
            let expected: Vec<_> = groups
                .into_iter()
                .map_while(|words| words)
                .flatten()
                .copied()
                .collect();
            for limit in 1..=expected.len() + 1 {
                let prefix = &expected[..limit.min(expected.len())];
                let stopped = limit <= expected.len();
                let mut seen = Arguments::new();
                let record = |seen: &mut Arguments, word: &[u8]| {
                    seen.push(word.to_vec());
                    seen.len() == limit
                };
                let result = walk(&args, Gnu, Limits::default(), |word| {
                    Ok(if record(&mut seen, word) {
                        Edit::Stop
                    } else {
                        Edit::Keep
                    })
                });
                assert_eq!(seen, prefix);
                if stopped || complete {
                    assert_eq!(result?.is_break(), stopped);
                } else {
                    assert_eq!(result.err().unwrap().kind(), io::ErrorKind::InvalidData);
                }

                seen.clear();
                let result = walk(&args, Gnu, Limits::default(), |word| {
                    Ok(if record(&mut seen, word) {
                        Edit::Stop
                    } else {
                        Edit::replace([b"+", word].concat())
                    })
                });
                assert_eq!(seen, prefix);
                if stopped {
                    assert!(result?.is_break());
                } else if complete {
                    let edited = result?
                        .continue_value()
                        .flatten()
                        .expect("the final word always changes");
                    let wanted: Arguments = expected.iter().map(|w| [b"+", *w].concat()).collect();
                    assert_eq!(visited_words(&edited.args, Gnu)?, wanted);
                } else {
                    assert_eq!(result.err().unwrap().kind(), io::ErrorKind::InvalidData);
                }
            }
        }
    }
    Ok(())
}

#[test]
fn relocated_include_preserves_symlink_then_parent_resolution()
-> Result<(), Box<dyn std::error::Error>> {
    let temp = tempfile::tempdir()?;
    let dir = temp.path();
    fs::create_dir_all(dir.join("target/sub"))?;
    std::os::unix::fs::symlink("target/sub", dir.join("link"))?;
    fs::write(dir.join("leaf"), b"lexical")?;
    fs::write(dir.join("target/leaf"), b"resolved")?;
    let root = dir.join("root");
    fs::write(&root, b"@link/../leaf replace")?;
    let args = [[b"@", root.as_os_str().as_bytes()].concat()];
    let prepared = replace_test_word(&args, FileRelative(None), Limits::default())?
        .expect("editing the second argument stages the parent file");
    assert_eq!(
        visited_words(&prepared.args, FileRelative(None))?,
        [b"resolved".as_slice(), b"new \"value\""]
    );
    Ok(())
}

#[test]
fn include_closes_before_decode_and_charges_before_prepare_errors()
-> Result<(), Box<dyn std::error::Error>> {
    struct Reject<'a>(&'a Path, bool);

    impl Syntax for Reject<'_> {
        type Word<'a> = &'a [u8];
        const STAGED_NAME: &'static CStr = c"include-load";

        fn next<'a>(
            &self,
            words: &'a [Argument],
            source: Option<&Path>,
        ) -> io::Result<Group<'a, Self::Word<'a>>> {
            Gnu.next(words, source)
        }

        fn decode(&self, bytes: &[u8]) -> io::Result<Arguments> {
            assert_eq!(bytes, b"'word with spaces'");
            for entry in fs::read_dir("/proc/self/fd")? {
                assert!(!fs::read_link(entry?.path()).is_ok_and(|path| path == self.0));
            }
            if self.1 {
                return Err(io::Error::from_raw_os_error(libc::EIO));
            }
            Gnu.decode(bytes)
        }

        fn prepare_file(&self, source: &Path, words: &mut [Argument]) -> io::Result<()> {
            assert_eq!(source, self.0);
            assert_eq!(words, [b"word with spaces"]);
            Err(io::Error::from_raw_os_error(libc::EIO))
        }

        fn encode(&self, words: &[Argument]) -> Vec<u8> {
            Gnu.encode(words)
        }
    }

    let directory = tempfile::tempdir()?;
    let mut path = directory.path().join(OsStr::from_bytes(b"included-\xff"));
    let input = b"'word with spaces'";
    match fs::write(&path, input) {
        Err(error) if error.raw_os_error() == Some(libc::EILSEQ) => {
            // Some test filesystems require UTF-8 path components.
            path.set_file_name("included");
            fs::write(&path, input)?;
        }
        result => result?,
    }
    let mut remaining = input.len() + 7;
    let result = load::run(
        &Reject(&path, false),
        path.as_os_str().as_bytes(),
        &mut remaining,
    );
    let failure = result.unwrap_err();
    assert_eq!(failure.path, path.as_os_str().as_bytes());
    assert!(matches!(failure.source, LoadError::Prepare(e) if e.raw_os_error() == Some(libc::EIO)));
    assert_eq!(remaining, 7);

    let error = walk(
        &[[b"@", path.as_os_str().as_bytes()].concat()],
        Reject(&path, false),
        Limits::default(),
        |_| unreachable!("preparation failure prevents visiting the file"),
    )
    .err()
    .unwrap();
    assert_eq!(error.path(), Some(path.as_path()));
    assert!(matches!(
        &error,
        Error::Load(FileError {
            source: LoadError::Prepare(_),
            ..
        })
    ));
    let cause = std::error::Error::source(&error)
        .and_then(|source| source.downcast_ref::<io::Error>())
        .expect("the response diagnostic retains the original I/O cause");
    assert_eq!(cause.raw_os_error(), Some(libc::EIO));
    assert_eq!(error.kind(), cause.kind());
    assert_eq!(
        error.to_string(),
        format!("response file {path:?}: {cause}")
    );
    let decode = walk(
        &[[b"@", path.as_os_str().as_bytes()].concat()],
        Reject(&path, true),
        Limits::default(),
        |_| unreachable!(),
    )
    .err()
    .unwrap();
    assert_eq!(decode.path(), error.path());
    assert_eq!(decode.io_error().unwrap().raw_os_error(), Some(libc::EIO));
    let projected = decode.into_io_error();
    assert_eq!(projected.kind(), error.kind());
    assert!(matches!(
        projected.get_ref().unwrap().downcast_ref::<Error>(),
        Some(Error::Load(FileError {
            source: LoadError::Decode(_),
            ..
        }))
    ));

    Ok(())
}

#[test]
fn response_conversion_retains_the_original_callback_payload() {
    let original = io::Error::new(
        io::ErrorKind::Interrupted,
        io::Error::from_raw_os_error(libc::EIO),
    );
    let payload = std::ptr::from_ref(original.get_ref().unwrap());
    let mut once = Some(original);
    let cause = walk(&[b"arg".to_vec()], Gnu, Limits::default(), |_| {
        Err(once.take().unwrap())
    })
    .err()
    .unwrap();
    let outer = cause.into_io_error();
    assert_eq!(outer.kind(), io::ErrorKind::Interrupted);
    assert_eq!(outer.raw_os_error(), None);
    let Error::Callback(source) = outer.downcast::<Error>().unwrap() else {
        panic!("the original callback error must survive conversion");
    };
    assert!(std::ptr::eq(source.get_ref().unwrap(), payload));
    assert_eq!(
        source.downcast::<io::Error>().unwrap().raw_os_error(),
        Some(libc::EIO)
    );
}

#[test]
fn quoted_diagnostic_keeps_path_bytes_and_stops_at_formatter_error() {
    use std::fmt::{self, Write as _};

    struct Limited(Vec<u8>, usize);
    impl fmt::Write for Limited {
        fn write_str(&mut self, chunk: &str) -> fmt::Result {
            let n = (self.1 - self.0.len()).min(chunk.len());
            self.0.extend_from_slice(&chunk.as_bytes()[..n]);
            if n == chunk.len() {
                Ok(())
            } else {
                Err(fmt::Error)
            }
        }
    }

    let diagnostic = Error::Load(FileError {
        path: b"\xF0\x9F\xA6\x80/\xff\xe2\x82\0'\"\\\n\t\r".to_vec(),
        source: LoadError::Read(ReadError::PathNotRegular),
    });
    let complete = "response file \"🦀/\\xFF\\xE2\\x82\\0'\\\"\\\\\\n\\t\\r\": input path is not a regular file";
    assert_eq!(diagnostic.to_string(), complete);
    for limit in 0..complete.len() {
        let mut writer = Limited(Vec::new(), limit);
        assert!(write!(writer, "{diagnostic}").is_err());
        assert_eq!(writer.0, complete.as_bytes()[..limit]);
    }
}

#[test]
fn failed_response_prefix_suppresses_source_display() {
    use std::fmt;
    use std::io::Write;
    use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};

    static CALLS: AtomicUsize = AtomicUsize::new(0);
    #[derive(Debug)]
    struct Reason;
    impl std::error::Error for Reason {}
    impl fmt::Display for Reason {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            CALLS.fetch_add(1, Relaxed);
            f.write_str("cause")
        }
    }

    let error = Error::Load(FileError {
        path: b"a\xff".to_vec(),
        source: LoadError::Decode(io::Error::other(Reason)),
    });
    let prefix = br#"response file "a\xFF": "#;
    let expected = [prefix.as_slice(), b"cause"].concat();
    for n in 0..=expected.len() {
        let mut buffer = vec![0; n];
        let result = write!(&mut buffer[..], "{error}");
        assert_eq!(result.is_ok(), n == expected.len());
        assert_eq!(buffer, expected[..n]);
        assert_eq!(CALLS.swap(0, Relaxed), usize::from(n >= prefix.len()));
    }
}

#[test]
fn empty_absolute_spelling_retains_the_native_resolution_failure() {
    let mut remaining = 7;
    let failure = load::run(&FileRelative(None), b"", &mut remaining).unwrap_err();
    assert!(failure.path.is_empty());
    assert_eq!(remaining, 7);
    let LoadError::Resolve(error) = failure.source else {
        panic!("an empty name must fail before opening");
    };
    assert_eq!(error.kind(), io::ErrorKind::InvalidInput);
    assert!(error.raw_os_error().is_none());
    assert!(error.get_ref().is_none());
    assert_eq!(error.to_string(), "cannot make an empty path absolute");
}

struct FieldSyntax<F>(F);

impl<F: Fn(&[u8], usize) -> io::Result<Option<IncludeField>>> Syntax for FieldSyntax<F> {
    type Word<'a> = &'a [u8];
    const STAGED_NAME: &'static CStr = c"field-syntax";

    fn next<'a>(
        &self,
        words: &'a [Argument],
        source: Option<&Path>,
    ) -> io::Result<Group<'a, Self::Word<'a>>> {
        Gnu.next(words, source)
    }

    fn next_file(
        &self,
        input: &[u8],
        _: Option<u8>,
        cursor: usize,
    ) -> io::Result<Option<IncludeField>> {
        (self.0)(input, cursor)
    }

    fn encode_file(&self, path: Vec<u8>, _: Option<u8>) -> Option<Vec<u8>> {
        Some([b"[", path.as_slice(), b"]"].concat())
    }

    fn decode(&self, contents: &[u8]) -> io::Result<Arguments> {
        Gnu.decode(contents)
    }
    fn encode(&self, words: &[Argument]) -> Vec<u8> {
        Gnu.encode(words)
    }
}

fn bracketed(input: &[u8], cursor: usize) -> io::Result<Option<IncludeField>> {
    let Some(offset) = input[cursor..].iter().position(|&b| b == b'[') else {
        return Ok(None);
    };
    let start = cursor + offset;
    let close = input[start + 1..]
        .iter()
        .position(|&b| b == b']')
        .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidData, "unclosed field"))?
        + start
        + 1;
    let end = close + 1;
    Ok(Some(IncludeField {
        span: start..end,
        next: end + usize::from(input.get(end) == Some(&b';')),
        decoded: Some(input[start + 1..close].to_vec()),
    }))
}

#[test]
fn opens_decoded_fields_and_splices_only_the_changed_raw_spelling()
-> Result<(), Box<dyn std::error::Error>> {
    let dir = tempfile::tempdir()?;
    let changed = dir.path().join("a,b");
    fs::write(&changed, b"replace")?;
    let sibling = response(b"unchanged");
    let tail = format!("; , [{}];  ", descriptor_path(&sibling));
    let words = [format!("@  [{}]{tail}", changed.display()).into_bytes()];
    let syntax = || FieldSyntax(bracketed);
    assert_eq!(
        visited_words(&words, syntax())?,
        [b"replace".to_vec(), b"unchanged".to_vec()]
    );
    let edited = replace_test_word(&words, syntax(), Limits::default())?.unwrap();
    let rendered = &edited.args[0];
    assert!(rendered.starts_with(b"@  [/proc/self/fd/"));
    assert!(rendered.ends_with(format!("]{tail}").as_bytes()));
    assert_eq!(
        visited_words(&edited.args, syntax())?,
        [b"new \"value\"".to_vec(), b"unchanged".to_vec()]
    );
    Ok(())
}

#[test]
fn field_parser_stops_at_the_first_reached_error() -> Result<(), Box<dyn std::error::Error>> {
    let dir = tempfile::tempdir()?;
    let file = dir.path().join("first");
    let words = [format!("@[{}];[unterminated", file.display()).into_bytes()];
    let inspect = |seen: &mut Vec<Vec<u8>>| {
        walk(&words, FieldSyntax(bracketed), Limits::default(), |w| {
            seen.push(w.to_vec());
            Ok(Edit::Keep)
        })
    };
    let mut seen = Vec::new();
    assert_eq!(
        inspect(&mut seen).err().unwrap().kind(),
        io::ErrorKind::NotFound
    );
    assert!(seen.is_empty());
    fs::write(file, b"first-word")?;
    assert_eq!(
        inspect(&mut seen).err().unwrap().to_string(),
        "unclosed field"
    );
    assert_eq!(seen, [b"first-word"]);
    Ok(())
}

#[test]
fn rejects_invalid_field_spans_before_opening_the_file() {
    for (start, end, next) in [
        (0, 0, 0),
        (2, 1, 2),
        (0, 2, 1),
        (0, 2, 3),
        (0, usize::MAX, usize::MAX),
    ] {
        let syntax = FieldSyntax(move |_: &[u8], _: usize| {
            Ok(Some(IncludeField {
                span: start..end,
                next,
                decoded: Some(b"missing".to_vec()),
            }))
        });
        let error = visited_words(&[b"@ab".to_vec()], syntax).unwrap_err();
        assert_eq!(error.kind(), io::ErrorKind::InvalidData);
        assert_eq!(error.to_string(), "invalid response-file field span");
    }
}

#[test]
fn rewrite_drops_the_editor_before_discarding_retained_inputs() {
    use std::cell::Cell;

    struct Editor<'a> {
        retained: Vec<u8>,
        alive_at_drop: &'a Cell<bool>,
    }
    impl Drop for Editor<'_> {
        fn drop(&mut self) {
            self.alive_at_drop.set(
                fs::read(OsStr::from_bytes(&self.retained)).is_ok_and(|bytes| bytes == b"stage"),
            );
        }
    }

    for reject_replacement in [false, true] {
        let observed = Cell::new(false);
        let mut editor = Editor {
            retained: Vec::new(),
            alive_at_drop: &observed,
        };
        let args = [b"stage".to_vec(), b"fail".to_vec()];
        let result = walk(&args, Gnu, Limits::default(), move |word| {
            let mut files = InputFiles::default();
            if word == b"fail" {
                assert!(!reject_replacement);
                assert_eq!(fs::read(OsStr::from_bytes(&editor.retained))?, b"stage");
                return Err(io::Error::other("later failure"));
            }
            let path = files.stage(c"editor-drop", word).map_err(|e| e.source)?;
            editor.retained.clone_from(&path);
            Ok(Edit::Replace(
                if reject_replacement { vec![0] } else { path },
                files,
            ))
        });
        if reject_replacement {
            assert!(matches!(
                result,
                Err(Error::Grammar((None, GrammarError::Nul)))
            ));
        } else {
            assert!(matches!(result, Err(Error::Callback(e)) if e.to_string() == "later failure"));
        }
        assert!(observed.get());
    }
}
