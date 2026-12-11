//! Check the initial image and initializer binding of the packaged executable.

use object::elf::{self, FileHeader64, Rela64};
use object::pod::{bytes_of, bytes_of_slice, slice_from_all_bytes};
use object::read::elf::{Dyn, ElfFile64, FileHeader, ProgramHeader, Rela};
use object::{LittleEndian, Object, ObjectSection, ObjectSymbol, SymbolKind};
use std::collections::BTreeMap;
use std::mem::{offset_of, size_of};

const LE: LittleEndian = LittleEndian;
type Elf<'a> = ElfFile64<'a, LittleEndian>;
type Header = FileHeader64<LittleEndian>;
const SECTION_OFFSET: std::ops::Range<usize> =
    offset_of!(Header, e_shoff)..offset_of!(Header, e_flags);
const SECTION_COUNTS: std::ops::Range<usize> = offset_of!(Header, e_shentsize)..size_of::<Header>();

fn loader_data(bytes: &[u8], offset: u64) -> Vec<u8> {
    let mut data = bytes.to_vec();
    for range in [SECTION_OFFSET, SECTION_COUNTS] {
        for i in range {
            if let Some(at) = (i as u64).checked_sub(offset)
                && let Some(byte) = data.get_mut(at as usize)
            {
                *byte = 0;
            }
        }
    }
    data
}

fn same_initial_image(actual: &Elf<'_>, release: &[u8], twin: &Elf<'_>, debug: &[u8]) {
    assert_eq!(
        loader_data(bytes_of(actual.elf_header()), 0),
        loader_data(bytes_of(twin.elf_header()), 0),
        "ELF loader header differs from the symbol-bearing twin"
    );
    assert_eq!(
        bytes_of_slice(actual.elf_program_headers()),
        bytes_of_slice(twin.elf_program_headers())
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
            let original = program.data(LE, release).unwrap();
            let reference = program.data(LE, debug).unwrap();
            assert!(
                loader_data(original, offset) == loader_data(reference, offset),
                "mapped bytes differ at file offset {offset:#x}"
            );
        }
    }
    ranges.sort_unstable();
    assert!(ranges.windows(2).all(|pair| pair[0].1 <= pair[1].0));
}

fn mapped<'a>(
    file: &Elf<'a>,
    data: &'a [u8],
    address: u64,
    size: u64,
    flags: elf::ProgramFlags,
) -> &'a [u8] {
    let mut found = file.elf_program_headers().iter().filter_map(|segment| {
        if segment.p_type(LE) != elf::PT_LOAD || !segment.p_flags(LE).contains(flags) {
            return None;
        }
        segment.data_range(LE, data, address, size).unwrap()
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

fn relative_addresses(file: &Elf<'_>, bytes: &[u8]) -> BTreeMap<u64, u64> {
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
        mapped(file, bytes, start, size, elf::PF_R),
        program.data(LE, bytes).unwrap()
    );
    let entries = program.dynamic(LE, bytes).unwrap().unwrap();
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
    let table = mapped(file, bytes, first, size, elf::PF_R);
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
        assert_eq!(offset % 8, 0);
        mapped(file, bytes, offset, 8, elf::PF_W);
        assert!(
            offset + 8 <= first || end <= offset,
            "relocation writes its input table"
        );
        assert!(
            addresses.insert(offset, addend).is_none(),
            "relative destination written twice"
        );
    }
    addresses
}

fn symbol(file: &Elf<'_>, name: &str) -> u64 {
    file.symbol_by_name(name)
        .unwrap_or_else(|| panic!("missing linked symbol {name}"))
        .address()
}

fn word(bytes: &[u8]) -> u64 {
    u64::from_le_bytes(bytes.try_into().unwrap())
}

// Decode only the address operands of the checked CRT instructions. The
// complete loop instruction words also fix the unsigned comparison and stride.
struct Code<'a, 'b> {
    file: &'a Elf<'b>,
    bytes: &'b [u8],
}

impl Code<'_, '_> {
    fn at(&self, ip: u64, len: usize) -> &[u8] {
        mapped(self.file, self.bytes, ip, len as u64, elf::PF_X)
    }

    fn a64(&self, ip: u64) -> u32 {
        u32::from_le_bytes(self.at(ip, 4).try_into().unwrap())
    }

    fn a64_branch(&self, ip: u64, opcode: u32, target: u64) {
        let inst = self.a64(ip);
        assert_eq!(inst & 0xfc000000, opcode);
        let delta = ((inst << 6) as i32 >> 4) as i64;
        assert_eq!(ip.checked_add_signed(delta).unwrap(), target);
    }

    fn a64_page(&self, ip: u64, register: u32) -> u64 {
        let inst = self.a64(ip);
        assert_eq!(inst & 0x9f00001f, 0x90000000 | register);
        let disp = ((inst >> 5) & 0x7ffff) << 2 | ((inst >> 29) & 3);
        let delta = ((disp << 11) as i32 as i64) << 1;
        (ip & !0xfff).checked_add_signed(delta).unwrap()
    }

    fn a64_got(&self, ip: u64, register: u32) -> u64 {
        let page = self.a64_page(ip, register);
        let load = self.a64(ip + 4);
        assert_eq!(load & 0xffc003ff, 0xf9400000 | register << 5 | register);
        let address = page + 8 * u64::from((load >> 10) & 0xfff);
        word(mapped(self.file, self.bytes, address, 8, elf::PF_R))
    }

    fn rip(&self, ip: u64, opcode: &[u8], target: u64) {
        assert_eq!(self.at(ip, opcode.len()), opcode);
        let next = ip + opcode.len() as u64 + 4;
        let delta = i32::from_le_bytes(self.at(next - 4, 4).try_into().unwrap());
        assert_eq!(next.checked_add_signed(i64::from(delta)).unwrap(), target);
    }

    fn aarch64(&self, first: u64, end: u64) {
        let start = symbol(self.file, "_start");
        let crt = symbol(self.file, "_start_c");
        let libc = symbol(self.file, "__libc_start_main");
        let stage2 = symbol(self.file, "libc_start_main_stage2");
        let init = symbol(self.file, "__libc_start_init");
        assert_eq!(self.a64(start + 8), 0x910003e0); // x0 = initial SP
        assert_eq!(self.a64(start + 20), 0x927cec1f); // align SP
        self.a64_branch(start + 24, 0x14000000, crt);
        assert_eq!(self.a64(crt + 4), 0xaa0003e2); // move initial SP to x2
        assert_eq!(self.a64(crt + 20), 0xf8408441); // argc load, advance to argv
        assert_eq!(self.a64_got(crt + 40, 0), symbol(self.file, "main"));
        self.a64_branch(crt + 48, 0x14000000, libc);
        self.a64_branch(libc + 36, 0x94000000, symbol(self.file, "__init_libc"));
        let add = self.a64(libc + 52);
        assert_eq!(add & 0xffc003ff, 0x91000063);
        assert_eq!(
            self.a64_page(libc + 48, 3) + u64::from((add >> 10) & 0xfff),
            stage2
        );
        assert_eq!(self.a64(libc + 60), 0xaa0303f0); // stage2 target into x16
        assert_eq!(self.a64(libc + 72), 0xd61f0200); // jump to x16
        assert_eq!(self.a64(stage2 + 28), 0xaa0003f6); // save main in x22
        self.a64_branch(stage2 + 32, 0x94000000, init);
        assert_eq!(self.a64(stage2 + 48), 0xd63f02c0); // call saved main
        self.a64_branch(init + 12, 0x94000000, symbol(self.file, "_init"));
        assert_eq!(self.a64_got(init + 16, 19), first);
        assert_eq!(self.a64_got(init + 24, 20), end);
        let loop_code = [0x14000003, 0xf8408660, 0xd63f0000, 0xeb13029f, 0x54ffffa8];
        for (i, inst) in loop_code.into_iter().enumerate() {
            assert_eq!(self.a64(init + 32 + 4 * i as u64), inst);
        }
    }

    fn x86_64(&self, first: u64, end: u64) {
        let start = symbol(self.file, "_start");
        let crt = self.file.symbol_by_name("_start_c").unwrap();
        let relocated = symbol(self.file, "__dls2");
        let libc = symbol(self.file, "__libc_start_main");
        let stage2 = symbol(self.file, "libc_start_main_stage2");
        let init = symbol(self.file, "__libc_start_init");
        assert_eq!(self.at(start, 6), [0x48, 0x31, 0xed, 0x48, 0x89, 0xe7]);
        let dynamic = symbol(self.file, "_DYNAMIC");
        let dynamic_segment = self
            .file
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
        self.rip(
            relocated + 23,
            &[0x48, 0x8d, 0x3d],
            symbol(self.file, "main"),
        );
        self.rip(relocated + 30, &[0xe9], libc);
        self.rip(libc + 32, &[0xe8], symbol(self.file, "__init_libc"));
        self.rip(libc + 37, &[0x48, 0x8d, 0x05], stage2);
        assert_eq!(self.at(libc + 61, 2), [0xff, 0xe0]); // jump to stage2
        assert_eq!(self.at(stage2 + 16, 3), [0x49, 0x89, 0xfd]); // save main in r13
        self.rip(stage2 + 28, &[0xe8], init);
        assert_eq!(self.at(stage2 + 41, 3), [0x41, 0xff, 0xd5]); // call saved main
        self.rip(init + 7, &[0xe8], symbol(self.file, "_init"));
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
    let twin = Elf::parse(debug.as_slice()).unwrap();
    same_initial_image(&actual, &release, &twin, &debug);

    let header = twin.elf_header();
    let relative = match (header.e_machine(LE), header.e_type(LE)) {
        (elf::EM_AARCH64, elf::ET_EXEC) => {
            assert!(
                twin.elf_program_headers()
                    .iter()
                    .all(|p| p.p_type(LE) != elf::PT_DYNAMIC)
            );
            BTreeMap::new()
        }
        (elf::EM_X86_64, elf::ET_DYN) => relative_addresses(&twin, &debug),
        architecture => panic!("unrecognized packaged CRT: {architecture:?}"),
    };
    assert_eq!(symbol(&twin, "_start"), actual.entry());
    assert_eq!(
        symbol(&twin, "__libc_start_init"),
        symbol(&twin, "libc_start_init")
    );
    let array = twin.section_by_name(".init_array").unwrap();
    let first = symbol(&twin, "__init_array_start");
    let end = symbol(&twin, "__init_array_end");
    assert_eq!(array.address(), first);
    assert_eq!(array.size(), end.checked_sub(first).unwrap());
    assert_eq!(first % 8, 0);
    let code = Code {
        file: &twin,
        bytes: &debug,
    };
    match header.e_machine(LE) {
        elf::EM_AARCH64 => code.aarch64(first, end),
        elf::EM_X86_64 => code.x86_64(first, end),
        _ => unreachable!(),
    }
    let words = mapped(&twin, &debug, first, array.size(), elf::PF_R);
    assert_eq!(words, array.data().unwrap());
    let mut retained = twin.symbols().filter(|s| {
        s.name()
            .is_ok_and(|name| name.ends_with("_12tool_wrapper4main15SAVE_INVOCATION"))
    });
    let slot = retained.next().unwrap();
    assert!(retained.next().is_none());
    assert_eq!(slot.kind(), SymbolKind::Data);
    assert_eq!(slot.size(), 8);
    assert_eq!(slot.address() % 8, 0);
    assert!(first <= slot.address() && slot.address() < end);
    let mut captures = twin.symbols().filter(|s| {
        s.name().is_ok_and(|name| {
            name.ends_with("_12tool_wrapper7process10invocation15save_invocation")
        })
    });
    let capture = captures.next().unwrap();
    assert!(captures.next().is_none());
    assert_eq!(capture.kind(), SymbolKind::Text);

    assert_eq!(words.len() % 8, 0);
    for (i, bytes) in words.chunks_exact(8).enumerate() {
        let address = first + 8 * i as u64;
        let target = if relative.is_empty() {
            word(bytes)
        } else {
            relative[&address]
        };
        mapped(&twin, &debug, target, 1, elf::PF_X);
        assert_eq!(
            target == capture.address(),
            address == slot.address(),
            "retained slot has wrong capture binding at {address:#x}"
        );
    }
    println!(
        "linked startup: initializer slot {} of {} targets save_invocation",
        (slot.address() - first) / 8,
        words.len() / 8
    );
}
