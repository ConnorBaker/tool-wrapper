//! Check the initial image and initializer binding of the packaged executable.

use object::elf::{self, FileHeader64, Rela64};
use object::pod::{bytes_of, bytes_of_slice, slice_from_all_bytes};
use object::read::elf::{Dyn, ElfFile64, ElfSymbol64, FileHeader, ProgramHeader, Rela};
use object::{LittleEndian, Object, ObjectSection, ObjectSymbol, SymbolKind};
use std::collections::BTreeMap;
use std::mem::size_of;

#[path = "../../proof/initializer_table.rs"]
#[allow(
    clippy::manual_is_multiple_of,
    reason = "The shared Verus refinement uses modulo arithmetic for the alignment law."
)]
mod initializer_table;
use initializer_table::WORD;

const LE: LittleEndian = LittleEndian;
type Elf<'a> = ElfFile64<'a, LittleEndian>;
type Header = FileHeader64<LittleEndian>;

// Strip may move or shorten the section table. Use the pre-strip file
// for symbol lookup only. Fetch the instructions and data from the release.
fn same_initial_image(actual: &Elf<'_>, names: &Elf<'_>) {
    let header = actual.elf_header();
    let expected = Header {
        e_shoff: header.e_shoff,
        e_shnum: header.e_shnum,
        e_shstrndx: header.e_shstrndx,
        ..*names.elf_header()
    };
    assert_eq!(
        bytes_of(header),
        bytes_of(&expected),
        "ELF loader header changed"
    );
    assert_eq!(
        bytes_of_slice(actual.elf_program_headers()),
        bytes_of_slice(names.elf_program_headers())
    );
    let mut ranges = Vec::new();
    for program in actual.elf_program_headers() {
        assert_ne!(program.p_type(LE), elf::PT_INTERP);
        if program.p_type(LE) == elf::PT_LOAD {
            let offset = program.p_offset(LE);
            let address = program.p_vaddr(LE);
            let size = program.p_memsz(LE);
            assert!(program.p_filesz(LE) <= size);
            ranges.push((address, address.checked_add(size).unwrap()));
            let original = program.data(LE, actual.data()).unwrap();
            let reference = program.data(LE, names.data()).unwrap();
            // The header has already been compared field by field.
            let skip = size_of::<Header>().saturating_sub(offset.try_into().unwrap());
            assert!(
                original[skip..] == reference[skip..],
                "mapped bytes differ at file offset {offset:#x}"
            );
        }
    }
    ranges.sort_unstable();
    assert!(ranges.windows(2).all(|pair| pair[0].1 <= pair[1].0));
}

fn mapped<'a>(file: &Elf<'a>, address: u64, size: u64, flags: elf::ProgramFlags) -> &'a [u8] {
    let mut found = file.elf_program_headers().iter().filter_map(|segment| {
        if segment.p_type(LE) != elf::PT_LOAD || !segment.p_flags(LE).contains(flags) {
            return None;
        }
        segment.data_range(LE, file.data(), address, size).unwrap()
    });
    let bytes = found
        .next()
        .expect("address outside initial file-backed mapping");
    assert!(
        found.next().is_none(),
        "ambiguous address in two load segments"
    );
    bytes
}

fn relative_addresses(file: &Elf<'_>) -> BTreeMap<u64, u64> {
    let mut dynamic = file
        .elf_program_headers()
        .iter()
        .filter(|segment| segment.p_type(LE) == elf::PT_DYNAMIC);
    let program = dynamic.next().expect("static PIE needs a dynamic table");
    assert!(dynamic.next().is_none());
    let start = program.p_vaddr(LE);
    let size = program.p_filesz(LE);
    assert_eq!(program.p_memsz(LE), size);
    assert_eq!(
        mapped(file, start, size, elf::PF_R),
        program.data(LE, file.data()).unwrap()
    );
    let entries = program.dynamic(LE, file.data()).unwrap().unwrap();
    let mut tags = BTreeMap::new();
    for entry in entries {
        let tag = entry.d_tag(LE);
        if tag == elf::DT_NULL {
            break;
        }
        assert_ne!(tag, elf::DT_NEEDED);
        assert!(tags.insert(tag, entry.d_val(LE)).is_none());
    }
    assert!(entries.iter().any(|entry| entry.d_tag(LE) == elf::DT_NULL));
    for tag in [elf::DT_RELSZ, elf::DT_RELRSZ, elf::DT_PLTRELSZ] {
        assert_eq!(tags.get(&tag).copied().unwrap_or_default(), 0);
    }
    let width = size_of::<Rela64<LittleEndian>>() as u64;
    let size = tags[&elf::DT_RELASZ];
    assert_eq!(tags[&elf::DT_RELAENT], width);
    assert!(size > 0 && size % width == 0);
    let first = tags[&elf::DT_RELA];
    let end = first.checked_add(size).unwrap();
    let table = mapped(file, first, size, elf::PF_R);
    let image_end = file
        .elf_program_headers()
        .iter()
        .filter(|segment| segment.p_type(LE) == elf::PT_LOAD)
        .map(|segment| {
            segment
                .p_vaddr(LE)
                .checked_add(segment.p_memsz(LE))
                .unwrap()
        })
        .max()
        .unwrap();
    let relocations: &[Rela64<LittleEndian>] = slice_from_all_bytes(table).unwrap();
    let mut addresses = BTreeMap::new();
    for entry in relocations {
        assert_eq!(entry.r_type(LE, false), elf::R_X86_64_RELATIVE);
        assert_eq!(entry.r_sym(LE, false), 0);
        let offset = entry.r_offset(LE);
        let addend = u64::try_from(entry.r_addend(LE)).unwrap();
        assert!(addend <= image_end);
        assert_eq!(offset % WORD as u64, 0);
        mapped(file, offset, WORD as u64, elf::PF_W);
        assert!(
            offset.checked_add(WORD as u64).unwrap() <= first || end <= offset,
            "relocation writes its input table"
        );
        assert!(
            addresses.insert(offset, addend).is_none(),
            "relative destination written twice"
        );
    }
    addresses
}

fn word(bytes: &[u8]) -> u64 {
    u64::from_le_bytes(bytes.try_into().unwrap())
}

// Decode only the address operands of the checked CRT instructions. The
// complete loop instruction words also fix the unsigned comparison and stride.
struct Code<'a, 'b> {
    image: &'a Elf<'b>,
    names: &'a Elf<'b>,
}

impl<'b> Code<'_, 'b> {
    fn symbol(&self, name: &str) -> u64 {
        self.names
            .symbol_by_name(name)
            .unwrap_or_else(|| panic!("missing linked symbol {name}"))
            .address()
    }

    fn role(
        &self,
        kind: SymbolKind,
        matches: impl Fn(&str) -> bool,
    ) -> ElfSymbol64<'b, '_, LittleEndian> {
        let mut found = self
            .names
            .symbols()
            .filter(|s| s.name().is_ok_and(&matches));
        let role = found.next().expect("missing Rust symbol");
        assert!(found.next().is_none(), "ambiguous Rust symbol");
        assert_eq!(role.kind(), kind);
        role
    }

    fn capture(&self) -> ElfSymbol64<'b, '_, LittleEndian> {
        self.role(SymbolKind::Text, |s| {
            s.ends_with("_12tool_wrapper7process10invocation15save_invocation")
        })
    }

    fn backtrace(&self) -> u64 {
        self.role(SymbolKind::Text, |name| {
            name.contains("__rust_begin_short_backtrace") && name.contains("ExitCode")
        })
        .address()
    }

    fn at(&self, ip: u64, len: usize) -> &[u8] {
        mapped(self.image, ip, len as u64, elf::PF_X)
    }

    fn a64(&self, ip: u64) -> u32 {
        u32::from_le_bytes(self.at(ip, 4).try_into().unwrap())
    }

    fn a64_words(&self, ip: u64, words: &[u32]) {
        for (i, &word) in words.iter().enumerate() {
            assert_eq!(
                self.a64(ip + 4 * i as u64),
                word,
                "instruction at {ip:#x}+{i}*4"
            );
        }
    }

    fn a64_branch_target(&self, ip: u64, opcode: u32) -> Option<u64> {
        let inst = self.a64(ip);
        if inst & 0xfc000000 != opcode {
            return None;
        }
        let delta = i64::from((inst << 6) as i32 >> 4);
        ip.checked_add_signed(delta)
    }

    fn a64_branch(&self, ip: u64, opcode: u32, target: u64) {
        assert_eq!(
            self.a64_branch_target(ip, opcode),
            Some(target),
            "branch at {ip:#x}"
        );
    }

    fn a64_page(&self, ip: u64, register: u32) -> u64 {
        self.a64_page_at(ip, register).unwrap_or_else(|| {
            panic!(
                "expected ADRP x{register} at {ip:#x}, got {:#010x}",
                self.a64(ip)
            )
        })
    }

    fn a64_page_at(&self, ip: u64, register: u32) -> Option<u64> {
        let inst = self.a64(ip);
        if inst & 0x9f00001f != 0x90000000 | register {
            return None;
        }
        let disp = ((inst >> 5) & 0x7ffff) << 2 | ((inst >> 29) & 3);
        let delta = ((disp << 11) as i32 as i64) << 1;
        (ip & !0xfff).checked_add_signed(delta)
    }

    fn a64_imm12(&self, ip: u64, opcode: u32) -> u64 {
        let instruction = self.a64(ip);
        assert_eq!(instruction & 0xffc003ff, opcode);
        u64::from((instruction >> 10) & 0xfff)
    }

    fn a64_got(&self, ip: u64, register: u32) -> u64 {
        let offset = self.a64_imm12(ip + 4, 0xf9400000 | register << 5 | register);
        let address = self.a64_page(ip, register).checked_add(8 * offset).unwrap();
        word(mapped(self.image, address, 8, elf::PF_R))
    }

    fn a64_address(&self, ip: u64, register: u32) -> u64 {
        self.a64_page(ip, register) + self.a64_imm12(ip + 4, 0x91000000 | register << 5 | register)
    }

    fn rip_operand(&self, ip: u64, opcode: &[u8], suffix: &[u8]) -> u64 {
        assert_eq!(self.at(ip, opcode.len()), opcode);
        let displacement = ip + opcode.len() as u64;
        let delta = i32::from_le_bytes(self.at(displacement, 4).try_into().unwrap());
        let end_of_displacement = displacement + 4;
        if !suffix.is_empty() {
            assert_eq!(self.at(end_of_displacement, suffix.len()), suffix);
        }
        (end_of_displacement + suffix.len() as u64)
            .checked_add_signed(i64::from(delta))
            .unwrap()
    }

    fn rip(&self, ip: u64, opcode: &[u8], target: u64) {
        assert_eq!(self.rip_operand(ip, opcode, &[]), target);
    }

    fn private_state(&self, address: u64, size: u64, name: &str, array: std::ops::Range<u64>) {
        let flag = self.names.symbol_by_name(name).unwrap();
        assert_eq!(flag.kind(), SymbolKind::Data);
        assert_eq!(flag.address(), address);
        assert_eq!(flag.size(), size);
        let end = address.checked_add(size).unwrap();
        assert!(end <= array.start || address >= array.end);
        assert!(self.image.elf_program_headers().iter().any(|p| {
            p.p_type(LE) == elf::PT_LOAD
                && p.p_flags(LE).contains(elf::PF_W)
                && !p.p_flags(LE).contains(elf::PF_X)
                && address.checked_sub(p.p_vaddr(LE)).is_some_and(|offset| {
                    offset.checked_add(size).is_some_and(|n| n <= p.p_memsz(LE))
                })
        }));
    }

    // The reads use the initialized musl auxv pointer or its secure byte.
    // The only non-stack write is to this thread's errno on a missing key.
    fn a64_auxv(&self, aux: u64) {
        self.a64_words(aux, &[0xf1005c1f, 0x54000120]);
        let libc = self.symbol("__libc");
        let page = self.a64_page(aux + 8, 1);
        assert_eq!(page + 8 * self.a64_imm12(aux + 12, 0xf9400022), libc + 8);
        self.a64_words(
            aux + 16,
            &[
                0xf9400041, 0xb40001e1, 0xeb00003f, 0x540000c0, 0x91004042, 0x17fffffb,
            ],
        );
        let page = self.a64_page(aux + 40, 0);
        assert_eq!(page + self.a64_imm12(aux + 44, 0x39400001), libc + 2);
        self.a64_words(
            aux + 48,
            &[
                0x14000002, 0xf9400441, 0xaa0103e0, 0xd2800001, 0xd2800002, 0xd2800010, 0xd2800011,
                0xd65f03c0, 0xa9be7bfd, 0x910003fd, 0xf9000fe1,
            ],
        );
        let errno = self.symbol("__errno_location");
        self.a64_branch(aux + 92, 0x94000000, errno);
        self.a64_words(
            aux + 96,
            &[
                0x52800042, 0xb9000002, 0xd2800001, 0xaa0103e0, 0xa8c27bfd, 0xd2800001, 0xd2800002,
                0xd2800010, 0xd2800011, 0xd65f03c0,
            ],
        );
        self.a64_words(
            errno,
            &[
                0xa9bf7bfd, 0xd53bd040, 0x910003fd, 0xd1029000, 0xa8c17bfd, 0xd65f03c0,
            ],
        );
    }

    fn saved_byte(&self) -> u64 {
        let cell = self.role(SymbolKind::Data, |s| {
            s.ends_with("_12tool_wrapper7process10invocation10INVOCATION.0")
        });
        self.zero_filled(cell, 1, 1)
    }

    fn a64_arguments(&self, main: u64, status: u64, shim: u64) {
        let arg = |suffix: &str| {
            self.zero_filled(self.role(SymbolKind::Data, |s| s.ends_with(suffix)), 8, 8)
        };
        let argc = arg("_3std3sys4args4unix3imp4ARGC.0");
        let argv = arg("_3std3sys4args4unix3imp4ARGV.0");
        assert_eq!(argv, argc + 8);
        let pair = argc..argv + 8;
        assert!(!pair.contains(&self.saved_byte()) && !pair.contains(&self.symbol("__environ")));
        // x19 holds argv and x22 holds sign-extended argc at the two stores.
        assert_eq!(self.a64(main + 0x20), 0xaa0103f3);
        assert_eq!(self.a64(main + 0x7c), 0x93407c16);
        assert_eq!(self.a64_address(status - 28, 8), argc);
        self.a64_words(status - 20, &[0xf9000116, 0xf9000513]);
        // args_os loads argv first, then argc only if the pointer is non-null.
        assert_eq!(
            self.a64_page(shim + 12, 8) + 8 * self.a64_imm12(shim + 16, 0xf940011a),
            argv
        );
        self.a64_words(shim + 20, &[0xb40001da]);
        assert_eq!(self.a64(shim + 28), 0xb200f3e9);
        assert_eq!(
            self.a64_page(shim + 24, 8) + 8 * self.a64_imm12(shim + 32, 0xf9400119),
            argc
        );
    }

    fn a64_saved_byte(&self, forward: ElfSymbol64<'_, '_, LittleEndian>) {
        let capture = self.capture();
        let cell = self.saved_byte();
        let stores = (0..(capture.size() / 4).saturating_sub(1))
            .filter(|i| {
                let ip = capture.address() + 4 * i;
                let store = self.a64(ip + 4);
                store & 0xffc003ff == 0x39000128
                    && self
                        .a64_page_at(ip, 9)
                        .map(|page| page + u64::from((store >> 10) & 0xfff))
                        == Some(cell)
            })
            .count();
        assert_eq!(stores, 1, "initializer writes the saved byte");
        let start = forward.address();
        let end = start.checked_add(forward.size()).unwrap();
        // A prologue may call an outlined frame helper. Stop at the first
        // branch away from the straight-line returning entry.
        let reads = (start..end)
            .step_by(4)
            .take_while(|&ip| {
                let word = self.a64(ip);
                word & 0xfc000000 != 0x14000000 // b
                    && word & 0xff000000 != 0x54000000 // b.cond
                    && !matches!(word & 0x7e000000, 0x34000000 | 0x36000000) // cbz/tbz family
                    && word & 0xfe000000 != 0xd6000000 // register branches and returns
            })
            .filter(|&ip| {
                let load = self.a64(ip);
                let base = (load >> 5) & 31;
                if load & 0xffc00000 != 0x39400000 || base == 31 || load & 31 == 31 {
                    return false;
                }
                for def in (0..(ip - start) / 4).rev().map(|i| start + i * 4) {
                    if let Some(page) = self.a64_page_at(def, base) {
                        return page + u64::from((load >> 10) & 0xfff) == cell;
                    }
                    let word = self.a64(def);
                    let stack_store = word & 0xffc003e0 == 0xf90003e0 // str xN, [sp, #off]
                        || word & 0xffe00fe0 == 0xf80003a0; // stur xN, [x29, #off]
                    let preserves_base = stack_store
                        || word & 31 != base
                            && match word & 0xffc00000 {
                                0xf9400000 => true,                      // ldr xN, [xM, #off]
                                0xa9400000 => (word >> 10) & 31 != base, // ldp xN, xO, [xM, #off]
                                _ => false,
                            };
                    if !preserves_base {
                        break;
                    }
                }
                false
            })
            .count();
        assert_eq!(reads, 1, "Tool::forward reads the same saved byte");
    }

    fn a64_initializers(&self, first: u64, end: u64, unwind: u64, lse: u64, cpu: u64) {
        self.a64_words(
            self.symbol("_init"),
            &[0xa9bf7bfd, 0x910003fd, 0xa8c17bfd, 0xd65f03c0],
        );

        self.a64_words(lse, &[0xf81f0ffe, 0xd2800200]); // __getauxval(AT_HWCAP)
        let aux = self.symbol("__getauxval");
        self.a64_branch(lse + 8, 0x94000000, aux);
        self.a64_auxv(aux);
        self.a64_words(lse + 12, &[0xd3482000]); // extract HWCAP_ATOMICS
        let page = self.a64_page(lse + 16, 1);
        assert_eq!(self.a64(lse + 20), 0xf84107fe); // restore LR
        self.private_state(
            page + self.a64_imm12(lse + 24, 0x39000020),
            1,
            "__aarch64_have_lse_atomics",
            first..end,
        );
        assert_eq!(self.a64(lse + 28), 0xd65f03c0);

        assert_eq!(self.a64(unwind), 0xa9bf7bfd);
        let page = self.a64_page(unwind + 4, 1);
        assert_eq!(self.a64(unwind + 8), 0x910003fd);
        let offset = self.a64_imm12(unwind + 12, 0x39400020);
        assert_eq!(self.a64(unwind + 16), 0x37000180); // already initialized, return
        assert_eq!(
            self.a64_got(unwind + 20, 0),
            0,
            "unexpected unwind registration target"
        );
        assert_eq!(self.a64(unwind + 28), 0x52800022);
        assert_eq!(offset, self.a64_imm12(unwind + 32, 0x39000022));
        self.private_state(page + offset, 1, "__initialized.2", first..end);
        assert_eq!(self.a64(unwind + 36), 0xb40000e0); // null target, return
        self.a64_words(unwind + 64, &[0xa8c17bfd, 0xd65f03c0]);

        // The constructor after capture queries AT_HWCAP and AT_HWCAP2.
        // Its helper must preserve the saved invocation and process state.
        let features = self.a64_address(cpu, 0);
        self.private_state(features, 8, "__aarch64_cpu_features", first..end);
        assert!(!(features..features + 8).contains(&self.saved_byte()));
        self.a64_words(
            cpu + 8,
            &[0xf9400000, 0xb4000040, 0xd65f03c0, 0xa9bd4ffe, 0xd2800200],
        );
        self.a64_branch(cpu + 28, 0x94000000, aux);
        self.a64_words(cpu + 32, &[0xaa0003f3, 0xd2800340]);
        self.a64_branch(cpu + 40, 0x94000000, aux);
        self.a64_words(
            cpu + 44,
            &[
                0xaa0003e2, 0xd2800303, 0xb2420260, 0x8b2363e1, 0xa901cfe3, 0xf90017e2,
            ],
        );
        self.a64_branch(
            cpu + 68,
            0x94000000,
            self.symbol("__init_cpu_features_constructor"),
        );
        self.a64_words(cpu + 72, &[0xa8c34ffe, 0xd65f03c0]);
    }

    fn x86_initializers(&self, first: u64, end: u64, unwind: u64, relative: &BTreeMap<u64, u64>) {
        assert_eq!(self.at(self.symbol("_init"), 3), [0x50, 0x58, 0xc3]);
        let flag = self.rip_operand(unwind, &[0x80, 0x3d], &[0]);
        assert_eq!(self.at(unwind + 7, 2), [0x75, 0x27]); // already initialized, return
        let weak = self.rip_operand(unwind + 9, &[0x48, 0x83, 0x3d], &[0]);
        assert_eq!(weak % 8, 0);
        assert!(!relative.contains_key(&weak));
        assert_eq!(
            word(mapped(self.image, weak, 8, elf::PF_R)),
            0,
            "unexpected unwind registration target"
        );
        assert_eq!(self.rip_operand(unwind + 17, &[0xc6, 0x05], &[1]), flag);
        self.private_state(flag, 1, "__initialized.2", first..end);
        assert!(!(weak..weak + 8).contains(&flag));
        assert_eq!(self.at(unwind + 24, 2), [0x74, 0x16]); // null target, return
        assert_eq!(self.at(unwind + 48, 1), [0xc3]);
    }

    fn zero_filled(
        &self,
        sym: ElfSymbol64<'_, '_, LittleEndian>,
        size: u64,
        alignment: u64,
    ) -> u64 {
        let address = sym.address();
        assert_eq!(sym.kind(), SymbolKind::Data);
        assert_eq!(sym.size(), size);
        assert_eq!(address % alignment, 0);
        assert!(self.image.elf_program_headers().iter().any(|p| {
            p.p_type(LE) == elf::PT_LOAD
                && p.p_flags(LE).contains(elf::PF_W)
                && !p.p_flags(LE).contains(elf::PF_X)
                && address.checked_sub(p.p_vaddr(LE)).is_some_and(|offset| {
                    offset >= p.p_filesz(LE)
                        && offset
                            .checked_add(size)
                            .is_some_and(|end| end <= p.p_memsz(LE))
                })
        }));
        address
    }

    fn tls_storage(&self) -> (u64, u64) {
        // The linked static template is empty. In both ABIs the TLS
        // coordinate selected by the loader is 8-byte aligned.
        let mut headers = self.image.elf_program_headers().iter();
        assert!(!headers.clone().any(|p| p.p_type(LE) == elf::PT_PHDR));
        let tls = headers.find(|p| p.p_type(LE) == elf::PT_TLS).unwrap();
        assert!(!headers.any(|p| p.p_type(LE) == elf::PT_TLS));
        assert_eq!(
            (tls.p_filesz(LE), tls.p_memsz(LE), tls.p_align(LE)),
            (0, 24, 8)
        );
        assert_eq!(tls.p_vaddr(LE) % 8, 0);
        let zero_filled = |name: &str, size: u64, alignment: u64| {
            self.zero_filled(self.names.symbol_by_name(name).unwrap(), size, alignment)
        };
        let builtin = zero_filled("builtin_tls", 336, 8);
        let lock = zero_filled("__thread_list_lock", 4, 4);
        assert!(builtin + 336 <= lock || lock + 4 <= builtin);
        (builtin, lock)
    }

    fn direct_exec(&self, execvpe: u64, execve: u64, fixed: bool) {
        let strchr = self.symbol("strchr");
        let getenv = self.symbol("getenv");
        let errno = self.symbol("__errno_location");
        let syscall_ret = self.symbol("__syscall_ret");
        if fixed {
            // Save the three incoming pointers in callee-saved registers.
            self.a64_words(execvpe, &[0xa9ba7bfd, 0x910003fd, 0xa9025bf5, 0xaa0003f5]);
            assert_eq!(
                self.a64_got(execvpe + 0x10, 0),
                self.symbol("__stack_chk_guard"),
            );
            self.a64_words(
                execvpe + 0x18,
                &[
                    0xa90153f3, 0xa90363f7, 0xa9046bf9, 0xaa0103f9, 0xaa0203fa, 0xa90573fb,
                    0xd10103ff, 0xf9400001, 0xf81f83a1, 0xd2800001,
                ],
            );
            let path = self.a64_address(execvpe + 0x40, 0);
            assert_eq!(mapped(self.image, path, 5, elf::PF_R), b"PATH\0");
            self.a64_branch(execvpe + 0x48, 0x94000000, getenv);
            self.a64_words(execvpe + 0x4c, &[0xaa0003f6]);
            self.a64_branch(execvpe + 0x50, 0x94000000, errno);
            self.a64_words(
                execvpe + 0x54,
                &[
                    0xaa0003f4, 0x52800040, 0xb9000280, 0x394002a0, 0x340007c0, 0xaa1503e0,
                    0x528005e1,
                ],
            );
            self.a64_branch(execvpe + 0x70, 0x94000000, strchr);
            // CBNZ selects the direct arm. Restore x0, x1 and x2 unchanged.
            self.a64_words(execvpe + 0x74, &[0xb5000360]);
            self.a64_words(execvpe + 0xe0, &[0xaa1a03e2, 0xaa1903e1, 0xaa1503e0]);
            self.a64_branch(execvpe + 0xec, 0x94000000, execve);
            self.a64_words(execve, &[0xa9bf7bfd, 0xd2801ba8, 0x910003fd, 0xd4000001]);
            self.a64_branch(execve + 16, 0x94000000, syscall_ret);
        } else {
            // Preserve the pathname in r12 and the two arrays in stack slots.
            assert_eq!(
                self.at(execvpe, 41),
                [
                    0x55, 0x48, 0x89, 0xe5, 0x41, 0x57, 0x41, 0x56, 0x41, 0x55, 0x41, 0x54, 0x49,
                    0x89, 0xfc, 0x53, 0x48, 0x83, 0xec, 0x58, 0x48, 0x89, 0x75, 0xb8, 0x48, 0x89,
                    0x55, 0xb0, 0x64, 0x48, 0x8b, 0x3c, 0x25, 0x28, 0, 0, 0, 0x48, 0x89, 0x7d,
                    0xc8,
                ]
            );
            let path = self.rip_operand(execvpe + 0x29, &[0x48, 0x8d, 0x3d], &[]);
            assert_eq!(mapped(self.image, path, 5, elf::PF_R), b"PATH\0");
            self.rip(execvpe + 0x30, &[0xe8], getenv);
            assert_eq!(self.at(execvpe + 0x35, 3), [0x48, 0x89, 0xc3]);
            self.rip(execvpe + 0x38, &[0xe8], errno);
            assert_eq!(
                self.at(execvpe + 0x3d, 28),
                [
                    0xc7, 0, 2, 0, 0, 0, 0x41, 0x80, 0x3c, 0x24, 0, 0x0f, 0x84, 1, 1, 0, 0, 0xbe,
                    0x2f, 0, 0, 0, 0x4c, 0x89, 0xe7, 0x49, 0x89, 0xc5,
                ]
            );
            self.rip(execvpe + 0x59, &[0xe8], strchr);
            assert_eq!(self.at(execvpe + 0x5e, 3), [0x48, 0x85, 0xc0]);
            self.rip(execvpe + 0x61, &[0x0f, 0x85], execvpe + 0xe7);
            assert_eq!(
                self.at(execvpe + 0xe7, 11),
                [
                    0x48, 0x8b, 0x55, 0xb0, 0x48, 0x8b, 0x75, 0xb8, 0x4c, 0x89, 0xe7,
                ]
            );
            self.rip(execvpe + 0xf2, &[0xe8], execve);
            assert_eq!(
                self.at(execve, 14),
                [
                    0x55, 0xb8, 0x3b, 0, 0, 0, 0x48, 0x89, 0xe5, 0x0f, 0x05, 0x48, 0x89, 0xc7,
                ]
            );
            self.rip(execve + 14, &[0xe8], syscall_ret);
        }
    }

    fn environment_and_sigpipe(&self, relative: &BTreeMap<u64, u64>) {
        let environ = self.symbol("__environ");
        let libc = self.symbol("__init_libc");
        let execvp = self.symbol("execvp");
        let execvpe = self.symbol("__execvpe");
        let execve = self.symbol("execve");
        let main = self.names.symbol_by_name("main").unwrap();
        let signal = self.symbol("signal");
        assert_eq!(self.symbol("environ"), environ);
        assert_eq!(environ % 8, 0);
        assert!(!relative.contains_key(&environ));
        self.direct_exec(execvpe, execve, relative.is_empty());
        assert!(self.image.elf_program_headers().iter().any(|segment| {
            segment.p_type(LE) == elf::PT_LOAD
                && segment.p_flags(LE).contains(elf::PF_W)
                && segment.p_vaddr(LE) <= environ
                && environ + 8 <= segment.p_vaddr(LE) + segment.p_memsz(LE)
        }));
        let code = self.at(main.address(), main.size() as usize);
        if relative.is_empty() {
            self.a64_words(libc + 0x10, &[0xaa0003f3]); // envp in x19
            assert_eq!(self.a64_got(libc + 0x28, 0), environ);
            self.a64_words(libc + 0x34, &[0xf9000013]); // store x19
            self.a64_words(execvp, &[0xa9bf7bfd]);
            assert_eq!(self.a64_got(execvp + 4, 2), environ);
            self.a64_words(execvp + 12, &[0x910003fd, 0xa8c17bfd, 0xf9400042]); // load x2
            self.a64_branch(execvp + 24, 0x14000000, execvpe);
            let signal_sites: Vec<_> = code
                .as_chunks::<4>()
                .0
                .iter()
                .copied()
                .map(u32::from_le_bytes)
                .collect::<Vec<_>>()
                .windows(2)
                .enumerate()
                .filter_map(|(i, pair)| (pair == [0x528001a0, 0x52800021]).then_some(i))
                .collect();
            assert_eq!(signal_sites.len(), 1);
            self.a64_branch(
                main.address() + 4 * signal_sites[0] as u64 + 8,
                0x94000000,
                signal,
            );
        } else {
            assert_eq!(self.at(libc + 0xb, 3), [0x49, 0x89, 0xfc]); // envp in r12
            self.rip(libc + 0x27, &[0x48, 0x8d, 0x05], environ);
            assert_eq!(self.at(libc + 0x2e, 3), [0x4c, 0x89, 0x20]); // store r12
            self.rip(execvp, &[0x48, 0x8d, 0x05], environ);
            assert_eq!(self.at(execvp + 7, 3), [0x48, 0x8b, 0x10]); // read the cell into rdx
            self.rip(execvp + 10, &[0xe9], execvpe);
            let operands = [0xbe, 1, 0, 0, 0, 0xbf, 13, 0, 0, 0]; // SIG_IGN and SIGPIPE
            let signal_sites: Vec<_> = code
                .windows(operands.len())
                .enumerate()
                .filter_map(|(i, bytes)| (bytes == operands).then_some(i))
                .collect();
            assert_eq!(signal_sites.len(), 1);
            let got = self.rip_operand(
                main.address() + signal_sites[0] as u64 + 10,
                &[0xff, 0x15],
                &[],
            );
            assert_eq!(relative[&got], signal);
        }
    }

    fn a64_libc_setup(&self) {
        let (builtin, lock) = self.tls_storage();
        let libc = self.symbol("__init_libc");
        let tls = self.symbol("__init_tls");
        let setup = self.symbol("__init_tp");
        let tp = self.symbol("__set_thread_area");
        self.a64_branch(libc + 0x24, 0x94000000, self.symbol("memset"));
        self.a64_words(libc + 0xfc, &[0x910183e0]); // the copied aux slots
        self.a64_branch(libc + 0x100, 0x94000000, tls);
        self.a64_words(libc + 0x104, &[0xf94097e0]); // AT_RANDOM
        self.a64_branch(libc + 0x108, 0x94000000, self.symbol("__init_ssp"));
        self.a64_words(libc + 0x10c, &[0xa94b83e1, 0xeb00003f, 0x54000280]); // equal UIDs
        self.a64_words(
            libc + 0x164,
            &[
                0xa94c83e1, 0xeb00003f, 0x54fffd61, 0xf9408fe0, 0xb5fffd20, 0x14000012,
            ],
        ); // equal GIDs and zero AT_SECURE branch to the exit
        self.a64_words(tls + 0x140, &[0xf105403f, 0x54000449]); // size <= builtin_tls
        assert_eq!(self.a64_address(tls + 0x1cc, 0), builtin);
        self.a64_branch(tls + 0x1d4, 0x14000000, tls + 0x164);
        self.a64_branch(tls + 0x164, 0x94000000, self.symbol("__copy_tls"));
        self.a64_branch(tls + 0x168, 0x94000000, setup);
        self.a64_words(setup + 0x14, &[0x91032000]); // td + 200
        self.a64_branch(setup + 0x18, 0x94000000, tp);
        self.a64_words(tp + 8, &[0xd51bd040]); // msr tpidr_el0, x0
        self.a64_words(setup + 0x34, &[0xd2800c08]); // set_tid_address
        assert_eq!(self.a64_address(setup + 0x3c, 0), lock);
        self.a64_words(setup + 0x44, &[0xd4000001]);
    }

    fn x86_libc_setup(&self) {
        let (builtin, lock) = self.tls_storage();
        let libc = self.symbol("__init_libc");
        let tls = self.symbol("__init_tls");
        let tp = self.symbol("__set_thread_area");
        self.rip(libc + 0x22, &[0xe8], self.symbol("memset"));
        assert_eq!(
            self.at(libc + 0xf6, 7),
            [0x48, 0x8d, 0xbd, 0xc0, 0xfe, 0xff, 0xff]
        );
        self.rip(libc + 0xfd, &[0xe8], tls);
        assert_eq!(self.at(libc + 0x102, 4), [0x48, 0x8b, 0x7d, 0x88]); // AT_RANDOM
        self.rip(libc + 0x106, &[0xe8], self.symbol("__init_ssp"));
        assert_eq!(
            self.at(libc + 0x10b, 16),
            [
                0x48, 0x8b, 0x85, 0x20, 0xff, 0xff, 0xff, 0x48, 0x39, 0x85, 0x18, 0xff, 0xff, 0xff,
                0x74, 0x5b,
            ]
        ); // equal UIDs
        assert_eq!(
            self.at(libc + 0x176, 28),
            [
                0x48, 0x8b, 0x85, 0x30, 0xff, 0xff, 0xff, 0x48, 0x39, 0x85, 0x28, 0xff, 0xff, 0xff,
                0x75, 0x95, 0x48, 0x83, 0xbd, 0x78, 0xff, 0xff, 0xff, 0x00, 0x75, 0x8b, 0xeb, 0x33,
            ]
        ); // equal GIDs and zero AT_SECURE branch to the exit
        self.rip(tls + 0x11d, &[0x48, 0x8d, 0x3d], builtin);
        assert_eq!(
            self.at(tls + 0x12f, 9),
            [0x48, 0x81, 0xfe, 0x50, 0x01, 0x00, 0x00, 0x76, 0x21]
        );
        self.rip(tls + 0x159, &[0xe8], self.symbol("__copy_tls"));
        assert_eq!(
            self.at(tls + 0x15e, 9),
            [0x48, 0x89, 0x00, 0x48, 0x89, 0xc7, 0x48, 0x89, 0xc3]
        );
        self.rip(tls + 0x167, &[0xe8], tp);
        assert_eq!(
            self.at(tp, 16),
            [
                0x48, 0x89, 0xfe, 0xbf, 0x02, 0x10, 0x00, 0x00, 0xb8, 0x9e, 0x00, 0x00, 0x00, 0x0f,
                0x05, 0xc3,
            ]
        ); // arch_prctl(ARCH_SET_FS, td)
        assert_eq!(self.at(tls + 0x184, 5), [0xb8, 0xda, 0, 0, 0]); // set_tid_address
        self.rip(tls + 0x189, &[0x48, 0x8d, 0x3d], lock);
        assert_eq!(self.at(tls + 0x190, 2), [0x0f, 0x05]);
    }

    fn aarch64(&self, first: u64, end: u64) {
        let start = self.symbol("_start");
        let crt = self.symbol("_start_c");
        let libc = self.symbol("__libc_start_main");
        let stage2 = self.symbol("libc_start_main_stage2");
        let init = self.symbol("__libc_start_init");
        assert_eq!(self.a64(start + 8), 0x910003e0); // x0 = initial SP
        assert_eq!(self.a64(start + 20), 0x927cec1f); // align SP
        self.a64_branch(start + 24, 0x14000000, crt);
        assert_eq!(self.a64(crt + 4), 0xaa0003e2); // move initial SP to x2
        assert_eq!(self.a64(crt + 20), 0xf8408441); // argc load, advance to argv
        assert_eq!(self.a64_got(crt + 40, 0), self.symbol("main"));
        self.a64_branch(crt + 48, 0x14000000, libc);
        self.a64_branch(libc + 36, 0x94000000, self.symbol("__init_libc"));
        assert_eq!(self.a64_address(libc + 48, 3), stage2);
        assert_eq!(self.a64(libc + 60), 0xaa0303f0); // stage2 target into x16
        assert_eq!(self.a64(libc + 72), 0xd61f0200); // jump to x16
        assert_eq!(self.a64(stage2 + 28), 0xaa0003f6); // save main in x22
        self.a64_branch(stage2 + 32, 0x94000000, init);
        assert_eq!(self.a64(stage2 + 48), 0xd63f02c0); // call saved main
        self.a64_branch(init + 12, 0x94000000, self.symbol("_init"));
        assert_eq!(self.a64_got(init + 16, 19), first);
        assert_eq!(self.a64_got(init + 24, 20), end);
        self.a64_words(
            init + 32,
            &[0x14000003, 0xf8408660, 0xd63f0000, 0xeb13029f, 0x54ffffa8],
        );
    }

    fn a64_exit(&self) {
        let stage2 = self.symbol("libc_start_main_stage2");
        let exit = self.symbol("exit");
        self.a64_branch(stage2 + 52, 0x94000000, exit); // pass main's unchanged w0

        // Keep the C status in callee-saved w19 across the three cleanup calls.
        assert_eq!(self.a64(exit + 52), 0x2a0003f3);
        for (delta, target) in [
            (56, "__funcs_on_exit"),
            (60, "__libc_exit_fini"),
            (64, "__stdio_exit"),
            (72, "_Exit"),
        ] {
            self.a64_branch(exit + delta, 0x94000000, self.symbol(target));
        }
        assert_eq!(self.a64(exit + 68), 0x2a1303e0);
        self.a64_words(
            self.symbol("__funcs_on_exit"),
            &[0xa9bf7bfd, 0x910003fd, 0xa8c17bfd, 0xd65f03c0],
        );
        let fini = self.symbol("__libc_exit_fini");
        assert_eq!(self.a64_got(fini + 12, 19), self.symbol("__fini_array_end"));
        assert_eq!(
            self.a64_got(fini + 20, 20),
            self.symbol("__fini_array_start")
        );
        self.a64_words(
            fini + 28,
            &[0x14000003, 0xf85f8e60, 0xd63f0000, 0xeb13029f, 0x54ffffa3],
        );
        self.a64_branch(fini + 56, 0x14000000, self.symbol("_fini"));

        // Pass the signed C int in x0 and select exit_group in x8. The raw
        // exit syscall loop is the fallback only if the first svc returns.
        self.a64_words(
            self.symbol("_Exit") + 4,
            &[
                0x93407c01, 0xd2800bc8, 0x910003fd, 0xaa0103e0, 0xd4000001, 0xaa0103e0, 0xd2800ba8,
                0xd4000001, 0x17fffffd,
            ],
        );

        let main = self.names.symbol_by_name("main").unwrap();
        let bytes = self.at(main.address(), main.size() as usize);
        let status = main.address()
            + 4 * bytes
                .as_chunks::<4>()
                .0
                .iter()
                .position(|word| *word == 0x12001c13u32.to_le_bytes())
                .unwrap() as u64;
        // main passes the shim in x0. The helper calls x0 once and returns
        // its byte. The shim uses the standalone adapter to call Tool::forward.
        let shim = self.role(SymbolKind::Text, |s| s.ends_with("_12tool_wrapper4main"));
        let forward = self.role(SymbolKind::Text, |s| {
            s.contains("_12tool_wrapper7process") && s.ends_with("7forward")
        });
        assert_eq!(self.a64_address(status - 12, 0), shim.address());
        let helper = self.backtrace();
        self.a64_branch(status - 4, 0x94000000, helper);
        self.a64_words(
            helper,
            &[0xa9bf7bfd, 0x910003fd, 0xd63f0000, 0xa8c17bfd, 0xd65f03c0],
        );
        self.a64_shim(shim, forward.address());
        self.a64_saved_byte(forward);
        self.a64_arguments(main.address(), status, shim.address());
        self.a64_branch(status + 20, 0x94000000, self.symbol("__errno_location"));
        self.a64_branch(status + 44, 0x94000000, self.symbol("__aarch64_cas8_acq"));
        assert_eq!(self.a64(status + 56), 0x2a1303e0); // return widened byte from w19
        assert_eq!(self.a64(status + 84), 0xd65f03c0);
    }

    fn a64_shim(&self, shim: ElfSymbol64<'_, '_, LittleEndian>, forward: u64) {
        let start = shim.address();
        let end = start.checked_add(shim.size()).unwrap();
        assert_eq!(shim.size() % 4, 0);
        let mut calls = (start..end)
            .step_by(4)
            .filter(|&ip| self.a64_branch_target(ip, 0x94000000) == Some(forward));
        let call = calls.next().expect("shim calls Tool::forward");
        assert!(calls.next().is_none(), "multiple calls to Tool::forward");
        assert!(start + 4 <= call && call + 20 <= end);

        // The returning exec path drops the same Tool before choosing 127.
        let argument = self.a64(call - 4);
        assert!(
            matches!(argument & 0xffc003ff, 0x910003e0 | 0xd10003a0),
            "Tool argument is a stack slot addressed from sp or x29"
        );
        assert_eq!(self.a64(call + 4), argument);
        let drop_tool = self.role(SymbolKind::Text, |name| {
            name.contains("drop_glueNtNtNt") && name.contains("_12tool_wrapper7process4tool4Tool")
        });
        self.a64_branch(call + 8, 0x94000000, drop_tool.address());
        let status = call + 12;
        let epilogue = if let Some(merge) = self.a64_branch_target(status + 4, 0x14000000) {
            assert!(start + 4 <= merge && merge + 16 <= end);
            self.a64_words(status, &[0x52800fe0]); // mov w0, #127
            self.a64_words(merge - 4, &[0x52800020]); // mov w0, #1
            merge
        } else {
            assert!(status + 12 <= end);
            let merge = self.a64_branch_target(status + 8, 0x14000000).unwrap();
            assert!(start + 4 <= merge && merge + 36 <= end);
            let value = self.a64(status) & 31;
            let clear = self.a64(merge + 4) & 31;
            let set = self.a64(merge + 8) & 31;
            let shift = self.a64(merge + 12) & 31;
            assert!([value, clear, set, shift].into_iter().all(|r| r != 31));
            assert!(value != clear && value != set && value != shift && clear != set);

            // Packed result: low bit selects the status at bit 8 (startup)
            // or bit 32 (exec). Check each reaching value and the shared use.
            self.a64_words(status, &[0xd2802000 | value, 0xf2c00fe0 | value]);
            self.a64_words(
                merge - 4,
                &[
                    0x52802020 | value,                          // mov wV, #0x101
                    0x7200001f | value << 5,                     // tst wV, #1
                    0x52800400 | clear,                          // mov wC, #32
                    0x52800100 | set,                            // mov wS, #8
                    0x9a801000 | clear << 16 | set << 5 | shift, // csel xT, xS, xC, ne
                    0x9ac02400 | shift << 16 | value << 5,       // lsr x0, xV, xT
                ],
            );
            merge + 20
        };

        // The common epilogue preserves the terminal byte in w0.
        let reserve = self.a64(start + 8);
        assert_eq!(reserve & 0xffc003ff, 0xd10003ff); // sub sp, sp, #frame
        self.a64_words(epilogue, &[reserve ^ 0x40000000]);
        let restore = self.a64_branch_target(epilogue + 4, 0x94000000).unwrap();
        self.a64_words(
            restore,
            &[
                0xa9454ff4, 0xa94457f6, 0xa9435ff8, 0xa94267fa, 0xa9416ffc, 0xd65f03c0,
            ],
        );
        self.a64_words(epilogue + 8, &[0xa8c67bfd, 0xd65f03c0]);
    }

    fn x86_exit(&self, relative: &BTreeMap<u64, u64>) {
        let stage2 = self.symbol("libc_start_main_stage2");
        let exit = self.symbol("exit");
        assert_eq!(self.at(stage2 + 44, 2), [0x89, 0xc7]); // eax to edi
        self.rip(stage2 + 46, &[0xe8], exit);
        assert_eq!(self.at(exit + 45, 2), [0x89, 0xfb]); // retain status in ebx
        for (delta, target) in [
            (51, "__funcs_on_exit"),
            (56, "__libc_exit_fini"),
            (63, "__stdio_exit"),
            (70, "_Exit"),
        ] {
            self.rip(exit + delta, &[0xe8], self.symbol(target));
        }
        assert_eq!(self.at(exit + 68, 2), [0x89, 0xdf]);
        assert_eq!(self.at(self.symbol("__funcs_on_exit"), 1), [0xc3]);
        let fini = self.symbol("__libc_exit_fini");
        self.rip(
            fini + 6,
            &[0x4c, 0x8d, 0x25],
            self.symbol("__fini_array_start"),
        );
        self.rip(
            fini + 14,
            &[0x48, 0x8d, 0x1d],
            self.symbol("__fini_array_end"),
        );
        assert_eq!(
            self.at(fini + 21, 15),
            [
                0xeb, 0x08, 0x48, 0x83, 0xeb, 0x08, 0x31, 0xc0, 0xff, 0x13, 0x49, 0x39, 0xdc, 0x72,
                0xf3,
            ]
        );
        self.rip(fini + 42, &[0xe9], self.symbol("_fini"));
        assert_eq!(
            self.at(self.symbol("_Exit"), 19),
            [
                0x48, 0x63, 0xff, 0xb8, 0xe7, 0, 0, 0, 0x0f, 0x05, 0xb8, 0x3c, 0, 0, 0, 0x0f, 0x05,
                0xeb, 0xf7,
            ]
        );

        let main = self.names.symbol_by_name("main").unwrap();
        let bytes = self.at(main.address(), main.size() as usize);
        let status = main.address()
            + bytes
                .windows(5)
                .position(|word| word == [0x0f, 0xb6, 0xd8, 0x8b, 0x05])
                .unwrap() as u64;
        self.rip(status - 5, &[0xe8], self.backtrace());
        let errno = self.rip_operand(status + 17, &[0xff, 0x15], &[]);
        assert_eq!(relative[&errno], self.symbol("__errno_location"));
        assert_eq!(self.at(status + 28, 5), [0xf0, 0x48, 0x0f, 0xb1, 0x0d]);
        assert_eq!(self.at(status + 39, 2), [0x89, 0xd8]); // return widened byte from ebx
        assert_eq!(self.at(status + 58, 1), [0xc3]);
    }

    fn x86_64(&self, first: u64, end: u64) {
        let start = self.symbol("_start");
        let crt = self.names.symbol_by_name("_start_c").unwrap();
        let relocated = self.symbol("__dls2");
        let libc = self.symbol("__libc_start_main");
        let stage2 = self.symbol("libc_start_main_stage2");
        let init = self.symbol("__libc_start_init");
        assert_eq!(self.at(start, 6), [0x48, 0x31, 0xed, 0x48, 0x89, 0xe7]);
        let dynamic = self.symbol("_DYNAMIC");
        let dynamic_segment = self
            .image
            .elf_program_headers()
            .iter()
            .find(|segment| segment.p_type(LE) == elf::PT_DYNAMIC)
            .unwrap();
        assert_eq!(dynamic, dynamic_segment.p_vaddr(LE));
        self.rip(start + 6, &[0x48, 0x8d, 0x35], dynamic);
        assert_eq!(self.at(start + 13, 4), [0x48, 0x83, 0xe4, 0xf0]);
        self.rip(start + 17, &[0xe8], crt.address());
        assert_eq!(
            self.at(crt.address() + 0x14d, 7),
            [0x48, 0x2b, 0x70, 0x10, 0x48, 0x89, 0xf2]
        ); // base = dynv - p_vaddr
        // This static PIE has only RELA. Check the machine loop's table and
        // size slots, end-relative scan, type test, store, and 24-byte step.
        assert_eq!(
            self.at(crt.address() + 0x18a, 0x45),
            [
                0x4c, 0x8b, 0x95, 0x08, 0xff, 0xff, 0xff, 0x48, 0x8b, 0x85, 0x10, 0xff, 0xff, 0xff,
                0x49, 0x01, 0xd2, 0x49, 0x01, 0xc2, 0xeb, 0x04, 0x48, 0x83, 0xe8, 0x18, 0x48, 0x85,
                0xc0, 0x74, 0x26, 0x4c, 0x89, 0xd6, 0x48, 0x29, 0xc6, 0x48, 0x8b, 0x4e, 0x08, 0x81,
                0xe1, 0xff, 0xff, 0xff, 0x7f, 0x48, 0x83, 0xf9, 0x08, 0x75, 0xe1, 0x4c, 0x8b, 0x5e,
                0x10, 0x48, 0x8b, 0x0e, 0x49, 0x01, 0xd3, 0x4c, 0x89, 0x1c, 0x11, 0xeb, 0xd1
            ]
        );
        let tail = crt.address() + crt.size() - 16;
        self.rip(tail, &[0x48, 0x8d, 0x05], relocated);
        assert_eq!(
            self.at(tail + 7, 9),
            [0x48, 0x89, 0xfe, 0x4c, 0x89, 0xcf, 0xc9, 0xff, 0xe0]
        );
        assert_eq!(self.at(relocated, 4), [0x48, 0x8d, 0x56, 0x08]); // argv = initial SP + 8
        assert_eq!(self.at(relocated + 11, 2), [0x8b, 0x36]); // load argc from initial SP
        self.rip(relocated + 23, &[0x48, 0x8d, 0x3d], self.symbol("main"));
        self.rip(relocated + 30, &[0xe9], libc);
        self.rip(libc + 32, &[0xe8], self.symbol("__init_libc"));
        self.rip(libc + 37, &[0x48, 0x8d, 0x05], stage2);
        assert_eq!(self.at(libc + 61, 2), [0xff, 0xe0]); // jump to stage2
        assert_eq!(self.at(stage2 + 16, 3), [0x49, 0x89, 0xfd]); // save main in r13
        self.rip(stage2 + 28, &[0xe8], init);
        assert_eq!(self.at(stage2 + 41, 3), [0x41, 0xff, 0xd5]); // call saved main
        self.rip(init + 7, &[0xe8], self.symbol("_init"));
        self.rip(init + 12, &[0x48, 0x8d, 0x1d], first);
        self.rip(init + 19, &[0x4c, 0x8d, 0x25], end);
        assert_eq!(
            self.at(init + 26, 13),
            [
                0xeb, 0x06, 0xff, 0x13, 0x48, 0x83, 0xc3, 0x08, 0x4c, 0x39, 0xe3, 0x72, 0xf5
            ]
        );
    }
}

fn main() {
    let args: Vec<_> = std::env::args_os().skip(1).collect();
    assert_eq!(args.len(), 2);
    let release = std::fs::read(&args[0]).unwrap();
    let debug = std::fs::read(&args[1]).unwrap();
    let actual = Elf::parse(release.as_slice()).unwrap();
    let names = Elf::parse(debug.as_slice()).unwrap();
    same_initial_image(&actual, &names);
    let code = Code {
        image: &actual,
        names: &names,
    };
    let header = actual.elf_header();
    let relative = match (header.e_machine(LE), header.e_type(LE)) {
        (elf::EM_AARCH64, elf::ET_EXEC) => {
            assert!(
                actual
                    .elf_program_headers()
                    .iter()
                    .all(|p| p.p_type(LE) != elf::PT_DYNAMIC)
            );
            BTreeMap::new()
        }
        (elf::EM_X86_64, elf::ET_DYN) => relative_addresses(&actual),
        architecture => panic!("unrecognized packaged CRT: {architecture:?}"),
    };
    assert_eq!(code.symbol("_start"), actual.entry());
    assert_eq!(
        code.symbol("__libc_start_init"),
        code.symbol("libc_start_init")
    );
    let array = actual.section_by_name(".init_array").unwrap();
    let first = code.symbol("__init_array_start");
    let end = code.symbol("__init_array_end");
    assert_eq!(array.address(), first);
    assert_eq!(array.size(), end.checked_sub(first).unwrap());
    match header.e_machine(LE) {
        elf::EM_AARCH64 => {
            code.aarch64(first, end);
            code.a64_libc_setup();
            code.a64_exit();
        }
        elf::EM_X86_64 => {
            code.x86_64(first, end);
            code.x86_libc_setup();
            code.x86_exit(&relative);
        }
        _ => unreachable!(),
    }
    code.environment_and_sigpipe(&relative);
    let words = mapped(&actual, first, array.size(), elf::PF_R);
    assert_eq!(words, array.data().unwrap());
    let slot = code.role(SymbolKind::Data, |s| {
        s.ends_with("_12tool_wrapper4main15SAVE_INVOCATION")
    });
    assert_eq!(slot.size(), WORD as u64);
    let words: &[object::U64<LittleEndian>] = slice_from_all_bytes(words).unwrap();
    let mut targets = Vec::new();
    for (address, slot) in (first..end).step_by(WORD).zip(words) {
        let target = if relative.is_empty() {
            slot.get(LE)
        } else {
            relative[&address]
        };
        mapped(&actual, target, 1, elf::PF_X);
        targets.push(usize::try_from(target).unwrap());
    }
    let unwind = code.symbol("__do_init");
    let cpu = match header.e_machine(LE) {
        elf::EM_AARCH64 => {
            let atomics = code.symbol("init_have_lse_atomics");
            let features = code.symbol("__init_cpu_features");
            code.a64_initializers(first, end, unwind, atomics, features);
            Some((atomics.try_into().unwrap(), features.try_into().unwrap()))
        }
        elf::EM_X86_64 => {
            code.x86_initializers(first, end, unwind, &relative);
            None
        }
        _ => unreachable!(),
    };
    let retained = initializer_table::constructor_slot(
        &targets,
        first.try_into().unwrap(),
        end.try_into().unwrap(),
        slot.address().try_into().unwrap(),
        code.capture().address().try_into().unwrap(),
        unwind.try_into().unwrap(),
        cpu,
    )
    .expect("unexpected linked constructor table");
    println!(
        "linked startup: initializer slot {} of {} targets save_invocation",
        retained,
        targets.len()
    );
}
