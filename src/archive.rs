//! Positioned reads of regular and thin `ar` archives.

#[cfg(kani)]
#[path = "../proof/archive/archive_fields.rs"]
mod archive_fields;
pub(crate) mod header;
mod index;
#[cfg(kani)]
#[path = "../proof/archive/kani_object.rs"]
mod kani_object;
pub(crate) mod layout;
#[cfg(any(test, kani))]
mod object_cases;
mod read;
mod thin;

#[cfg(test)]
use header::{MAGIC, THIN_MAGIC};
pub use read::Archive;
#[cfg(test)]
use read::MAGIC_SIZE;
use std::io;
use std::ops::ControlFlow;

pub use header::MemberHeader;

impl MemberHeader<'_> {
    /// The decimal date field with its ASCII padding removed.
    #[must_use]
    pub const fn date(&self) -> &[u8] {
        header::date(self.fields).trim_ascii()
    }
}

#[cfg(test)]
const _: () = {
    use object::archive::Header;
    use std::mem::offset_of;
    assert!(u64::from_ne_bytes(MAGIC) == u64::from_ne_bytes(object::archive::MAGIC));
    assert!(u64::from_ne_bytes(THIN_MAGIC) == u64::from_ne_bytes(object::archive::THIN_MAGIC));
    assert!(MAGIC.len() as u64 == MAGIC_SIZE && THIN_MAGIC.len() as u64 == MAGIC_SIZE);
    assert!(header::LENGTH == size_of::<Header>() && align_of::<Header>() == 1);
    assert!(header::DATE == offset_of!(Header, date));
    assert!(header::MODE == offset_of!(Header, mode));
    assert!(offset_of!(Header, name) == 0 && offset_of!(Header, uid) == 28);
    assert!(offset_of!(Header, size) == 48 && offset_of!(Header, terminator) == 58);
};

fn malformed() -> io::Error {
    io::Error::new(io::ErrorKind::InvalidData, "malformed ar archive")
}

impl<R: FnMut(u64, &mut [u8]) -> io::Result<()>> Archive<R> {
    /// Recognize the archive magic. A non-archive returns `Ok(None)`.
    ///
    /// # Errors
    /// Returns the reader's error if the magic bytes cannot be read.
    pub fn open(size: u64, read: R) -> io::Result<Option<Self>> {
        read::open_read(size, read)
    }

    /// Walk physical headers, validating bounds through the last visited member.
    /// Returning `Break` leaves later headers unread.
    ///
    /// # Errors
    ///
    /// Returns an error from reading, physical layout validation, or the visitor.
    /// Earlier calls to the visitor may already have taken effect.
    pub fn visit_headers(
        &mut self,
        mut visit: impl FnMut(&MemberHeader<'_>) -> io::Result<ControlFlow<()>>,
    ) -> io::Result<ControlFlow<()>> {
        layout::visit_headers(self, &mut visit, malformed)
    }

    /// Visit each external GNU thin member in physical order.
    ///
    /// The callback receives the header's byte offset and its borrowed path.
    /// Repeats have separate visits. Nested members name their containing
    /// archive. A regular archive has no external members. Each visit starts
    /// at byte eight. Returning `Break` leaves later members unread.
    ///
    /// # Errors
    ///
    /// Stop at the first reader, allocation, format or visitor error. Earlier
    /// visits can already have taken effect. A name table must precede any
    /// reference and each reference must start a whole GNU name.
    pub fn visit_thin_members(
        &mut self,
        mut visit: impl FnMut(u64, &[u8]) -> io::Result<ControlFlow<()>>,
    ) -> io::Result<ControlFlow<()>> {
        thin::visit(self, &mut visit, malformed, |len| {
            thin::allocate(len, |bytes, n| {
                bytes.try_reserve_exact(n).map_err(io::Error::other)
            })
        })
    }
}

#[test]
fn thin_members_preserve_multiplicity_and_the_prefix_before_a_short_tail() {
    let mut image = THIN_MAGIC.to_vec();
    for raw in [
        b"abcdefghijklmno".as_slice(),
        b"abcdefghijklmno/",
        b"abcdefghijklmno",
        b"later/",
    ] {
        let mut bytes = [b' '; header::LENGTH];
        bytes[..raw.len()].copy_from_slice(raw);
        bytes[48] = b'0';
        bytes[58..].copy_from_slice(b"`\n");
        image.extend(bytes);
    }
    let complete = image.len();
    image.push(0);
    for size in [complete, image.len()] {
        let mut archive = Archive::open(size as u64, |at, into: &mut [u8]| {
            let at = usize::try_from(at).unwrap();
            into.copy_from_slice(&image[at..at + into.len()]);
            Ok(())
        })
        .unwrap()
        .unwrap();
        let mut paths = Vec::new();
        let result = archive.visit_thin_members(|at, path| {
            paths.push((at, path.to_vec()));
            Ok(ControlFlow::Continue(()))
        });
        assert_eq!(
            result.map_err(|e| e.kind()),
            if size == complete {
                Ok(ControlFlow::Continue(()))
            } else {
                Err(io::ErrorKind::InvalidData)
            }
        );
        let repeated = b"abcdefghijklmno".to_vec();
        assert_eq!(
            paths,
            [
                (8, repeated.clone()),
                (68, repeated.clone()),
                (128, repeated),
                (188, b"later".to_vec())
            ]
        );
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    // Output of GNU ar crT thin.a first.a "other name.a". The first archive
    // contains one member and the second contains two three-byte members.
    const NESTED: &[u8] = b"!<thin>\n//                                              24        `\nfirst.a/\nother name.a/\n\n/0:8            0           0     0     644     3         `\n/9:8            0           0     0     644     3         `\n/9:72           0           0     0     644     3         `\n";

    fn check_twice(data: &[u8], expected: &[&[u8]], reply: Result<(), io::ErrorKind>) {
        let mut archive = Archive::open(data.len() as u64, |at, into: &mut [u8]| {
            let at = usize::try_from(at).unwrap();
            into.copy_from_slice(&data[at..at + into.len()]);
            Ok(())
        })
        .unwrap()
        .unwrap();
        for _ in 0..2 {
            let mut paths = Vec::new();
            let result = archive.visit_thin_members(|_, path| {
                paths.push(path.to_vec());
                Ok(std::ops::ControlFlow::Continue(()))
            });
            assert_eq!(
                result
                    .map(|v| assert!(v.is_continue()))
                    .map_err(|e| e.kind()),
                reply
            );
            assert_eq!(paths, expected);
        }
    }

    #[test]
    fn reused_cursor_delivers_the_current_readers_partial_fill() {
        let mut round = 0_u8;
        let mut archive = Archive::open(68, |at, into: &mut [u8]| {
            assert!(into.iter().all(|byte| *byte == 0));
            match at {
                0 => into.copy_from_slice(&THIN_MAGIC),
                8 => {
                    round += 1;
                    // Deliberately leave padding and unrelated fields untouched.
                    into[0] = b'x';
                    into[16] = round;
                    into[48..58].copy_from_slice(b"0         ");
                    into[58..].copy_from_slice(b"`\n");
                }
                _ => panic!("unexpected header offset {at}"),
            }
            Ok(())
        })
        .unwrap()
        .unwrap();
        for expected in [1, 2] {
            let reply = archive.visit_headers(|header| {
                assert_eq!(header.fields[16], expected);
                assert_eq!(&header.fields[17..28], &[0; 11]);
                Ok(ControlFlow::Continue(()))
            });
            assert_eq!(reply.unwrap(), ControlFlow::Continue(()));
        }
        assert_eq!(round, 2);
    }

    #[test]
    fn header_visitor_keeps_the_exact_terminal_reply_and_read_prefix() {
        for (decision, reply) in [
            (Ok(ControlFlow::Break(())), Ok(ControlFlow::Break(()))),
            (Err(23), Err(23)),
            (Ok(ControlFlow::Continue(())), Err(5)),
        ] {
            let mut reads = Vec::new();
            let mut archive = Archive::open(NESTED.len() as u64, |at, into: &mut [u8]| {
                reads.push((at, into.len()));
                if at == 92 {
                    return Err(io::Error::from_raw_os_error(5));
                }
                let at = usize::try_from(at).unwrap();
                into.copy_from_slice(&NESTED[at..at + into.len()]);
                Ok(())
            })
            .unwrap()
            .unwrap();
            let mut visits = 0;
            let result = archive.visit_headers(|_| {
                visits += 1;
                decision.map_err(io::Error::from_raw_os_error)
            });
            assert_eq!(result.map_err(|e| e.raw_os_error().unwrap()), reply);
            assert_eq!(visits, 1);
            let expected = [(0, 8), (8, 60), (92, 60)];
            assert_eq!(reads, expected[..if reply == Err(5) { 3 } else { 2 }]);
        }
    }

    #[test]
    fn skip_stored_tables_without_rereading_headers() {
        let mut image = THIN_MAGIC.to_vec();
        for field in [b"/".as_slice(), b"/", b"//", b"/", b"a"] {
            let mut raw = [b' '; header::LENGTH];
            raw[..field.len()].copy_from_slice(field);
            raw[48] = b'0';
            raw[58..].copy_from_slice(b"`\n");
            image.extend_from_slice(&raw);
        }
        let mut reads = Vec::new();
        let mut archive = Archive::open(image.len() as u64, |at, into: &mut [u8]| {
            reads.push(at);
            let start = usize::try_from(at).unwrap();
            into.copy_from_slice(&image[start..start + into.len()]);
            Ok(())
        })
        .unwrap()
        .unwrap();
        let mut paths = Vec::new();
        let flow = archive
            .visit_thin_members(|_, p| {
                paths.push(p.to_vec());
                Ok(std::ops::ControlFlow::Continue(()))
            })
            .unwrap();
        assert!(flow.is_continue());
        assert_eq!(paths, [b"a"]);
        assert_eq!(reads, [0, 8, 68, 128, 188, 248]);
    }

    #[test]
    fn a_name_table_can_follow_inline_members_but_must_precede_its_references() {
        let mut data = THIN_MAGIC.to_vec();
        let inline = b"first/                                          0         \x60\n";
        let reference = b"/0                                              0         \x60\n";
        let names = b"//                                              4         \x60\nxy/\n";
        data.extend(inline);
        data.extend(names);
        data.extend(reference);
        check_twice(&data, &[b"first", b"xy"], Ok(()));

        data.truncate(THIN_MAGIC.len() + header::LENGTH);
        data.extend(reference);
        data.extend(names);
        check_twice(&data, &[b"first"], Err(io::ErrorKind::InvalidData));
    }

    #[test]
    fn a_bad_inline_name_stops_delivery_after_earlier_fields() {
        let mut data = THIN_MAGIC.to_vec();
        for field in [b"one/", b"x\0y/", b"two/"] {
            let mut raw = [b' '; header::LENGTH];
            raw[..field.len()].copy_from_slice(field);
            raw[48] = b'0';
            raw[58..].copy_from_slice(b"\x60\n");
            data.extend(raw);
        }
        check_twice(&data, &[b"one"], Err(io::ErrorKind::InvalidData));
    }

    #[test]
    fn nested_members_report_the_containing_archive() {
        let mut data = NESTED.to_vec();
        data.extend_from_slice(&NESTED[NESTED.len() - header::LENGTH..]);
        let paths = [b"first.a".as_slice(), b"other name.a", b"other name.a"];
        check_twice(&data, &[paths[0], paths[1], paths[2], paths[2]], Ok(()));

        // A syntactically valid table index into a name's interior fails when
        // that member is reached, just like invalid decimal syntax.
        let last = data.len() - header::LENGTH;
        data[last + 1] = b'1';
        check_twice(&data, &paths, Err(io::ErrorKind::InvalidData));
        data[last + 3] = b'+';
        check_twice(&data, &paths, Err(io::ErrorKind::InvalidData));
    }

    #[test]
    fn nested_callbacks_borrow_the_physical_table_entries() {
        let table_start = THIN_MAGIC.len() + header::LENGTH;
        let address = std::cell::Cell::new(None);
        let mut archive = Archive::open(NESTED.len() as u64, |at, into: &mut [u8]| {
            let at = usize::try_from(at).unwrap();
            if at == table_start {
                address.set(Some(into.as_ptr().addr()));
            }
            into.copy_from_slice(&NESTED[at..at + into.len()]);
            Ok(())
        })
        .unwrap()
        .unwrap();
        let mut offsets = Vec::new();
        let flow = archive
            .visit_thin_members(|_, path| {
                let index = path
                    .as_ptr()
                    .addr()
                    .checked_sub(address.get().unwrap())
                    .unwrap();
                let at = table_start + index;
                assert_eq!(path, &NESTED[at..at + path.len()]);
                offsets.push(at);
                Ok(ControlFlow::Continue(()))
            })
            .unwrap();
        assert!(flow.is_continue());
        assert_eq!(offsets, [68, 77, 77]);
    }

    #[test]
    fn thin_visits_stop_at_each_read_or_callback() {
        use std::cell::Cell;
        // A zero length denotes a visit. The two occurrences at 152 and
        // 212 name the same external file.
        let events = [
            (0, 8),
            (8, 60),
            (68, 24),
            (92, 60),
            (92, 0),
            (152, 60),
            (152, 0),
            (212, 60),
            (212, 0),
        ];
        for short in [false, true] {
            for stop in 0..=events.len() {
                let visit = events.get(stop).is_some_and(|e| e.1 == 0);
                for interrupt in [false, true].into_iter().take(if visit { 2 } else { 1 }) {
                    let seen = Cell::new(0);
                    let event = |at, len| {
                        let step = seen.get();
                        assert_eq!((at, len), events[step]);
                        seen.set(step + 1);
                        if step != stop {
                            Ok(ControlFlow::Continue(()))
                        } else if interrupt {
                            Ok(ControlFlow::Break(()))
                        } else {
                            Err(io::Error::from_raw_os_error(
                                41 + i32::try_from(step).unwrap(),
                            ))
                        }
                    };
                    let opened = Archive::open(
                        NESTED.len() as u64 + u64::from(short),
                        |at, buf: &mut [u8]| {
                            let _ = event(at, buf.len())?;
                            assert!(buf.iter().all(|&b| b == 0));
                            buf.copy_from_slice(&NESTED[at as usize..][..buf.len()]);
                            Ok(())
                        },
                    );
                    let reply = opened.and_then(|a| {
                        a.unwrap().visit_thin_members(|at, name| {
                            assert_eq!(
                                name,
                                if at == 92 {
                                    b"first.a".as_slice()
                                } else {
                                    b"other name.a"
                                }
                            );
                            event(at, 0)
                        })
                    });
                    assert_eq!(seen.get(), (stop + 1).min(events.len()));
                    if interrupt {
                        assert_eq!(reply.unwrap(), ControlFlow::Break(()));
                    } else if stop < events.len() {
                        assert_eq!(
                            reply.unwrap_err().raw_os_error(),
                            Some(41 + i32::try_from(stop).unwrap())
                        );
                    } else if short {
                        assert_eq!(reply.unwrap_err().kind(), io::ErrorKind::InvalidData);
                    } else {
                        assert_eq!(reply.unwrap(), ControlFlow::Continue(()));
                    }
                }
            }
        }
    }

    #[test]
    fn regular_archives_have_no_thin_visits_or_reads() {
        let mut archive = Archive::open(u64::MAX, |at, b: &mut [u8]| {
            assert_eq!(at, 0);
            b.copy_from_slice(&MAGIC);
            Ok(())
        })
        .unwrap()
        .unwrap();
        assert!(
            archive
                .visit_thin_members(|_, _| panic!("regular member"))
                .unwrap()
                .is_continue()
        );
    }

    #[test]
    fn duplicate_table_stops_at_its_header_after_an_inline_visit() {
        let mut image = THIN_MAGIC.to_vec();
        image.extend(b"//                                              3         `\na/\n\n");
        image.extend(b"x/                                              9         `\n");
        image.extend(b"//                                              3         `\nb/\n\n");
        let mut reads = Vec::new();
        let mut archive = Archive::open(image.len() as u64, |at, buf: &mut [u8]| {
            reads.push((at, buf.len()));
            buf.copy_from_slice(&image[at as usize..][..buf.len()]);
            Ok(())
        })
        .unwrap()
        .unwrap();
        let mut visits = Vec::new();
        let err = archive
            .visit_thin_members(|at, path| {
                visits.push((at, path.to_vec()));
                Ok(ControlFlow::Continue(()))
            })
            .unwrap_err();
        assert_eq!(err.kind(), io::ErrorKind::InvalidData);
        assert_eq!(reads, [(0, 8), (8, 60), (68, 3), (72, 60), (132, 60)]);
        assert_eq!(visits, [(72, b"x".to_vec())]);
    }

    #[test]
    fn table_allocation_refusal_prevents_reading_the_table() {
        let mut archive = Archive::open(NESTED.len() as u64, |at, buf: &mut [u8]| {
            assert!(at == 0 || at == 8);
            buf.copy_from_slice(&NESTED[at as usize..][..buf.len()]);
            Ok(())
        })
        .unwrap()
        .unwrap();
        let error = thin::visit(
            &mut archive,
            &mut |_, _| panic!("unexpected member"),
            malformed,
            |len| {
                assert_eq!(len, 24);
                Err(io::ErrorKind::OutOfMemory.into())
            },
        )
        .unwrap_err();
        assert_eq!(error.kind(), io::ErrorKind::OutOfMemory);
    }

    #[test]
    fn name_table_preserves_the_positioned_read_error() {
        let mut archive = Archive::open(NESTED.len() as u64, |at, into: &mut [u8]| {
            if at == 8 + header::LENGTH as u64 {
                return Err(io::Error::from_raw_os_error(5));
            }
            let at = usize::try_from(at).unwrap();
            into.copy_from_slice(&NESTED[at..at + into.len()]);
            Ok(())
        })
        .unwrap()
        .unwrap();
        let err = archive
            .visit_thin_members(|_, _| panic!("unexpected callback"))
            .unwrap_err();
        assert_eq!(err.raw_os_error(), Some(5));
    }
}
