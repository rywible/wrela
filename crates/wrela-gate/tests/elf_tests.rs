use std::time::Duration;
use wrela_gate::elf::*;
use wrela_spec::MAX_PROGRAM_WORDS;

const RET: u32 = 0x0000_8067; // jalr x0, ra, 0

#[test]
fn qemu_pure_mode_reads_in_base_len_and_extra_arg() {
    let words = [
        0x0005_3283u32,
        0x0085_3303u32,
        0x0062_82b3u32,
        0x00b2_82b3u32,
        0x00c2_8533u32,
        RET,
    ];
    let xs = [100u64, 250u64, 999u64];
    let extra = 7u64;
    let result = run_pure_qemu(&words, &xs, extra).expect("qemu-riscv64 pure run must succeed");
    assert_eq!(result, 100 + 250 + 3 + 7);
}

#[test]
fn qemu_pure_multi_array_and_array_output_via_out_base() {
    let words = [
        stub_ld(5, 10, 0),
        stub_ld(6, 10, 16),
        0x0062_82b3u32,
        0x00d2_82b3u32,
        stub_sd(16, 5, 0),
        stub_ld(5, 10, 8),
        stub_ld(6, 10, 24),
        0x0062_82b3u32,
        0x00d2_82b3u32,
        stub_sd(16, 5, 8),
        0x00c5_8533u32,
        RET,
    ];
    let out = run_pure_qemu_v2(&words, &[10, 20, 3, 4], [2, 2, 5, 0, 0], 2, true)
        .expect("multi-array pure array-output run must succeed");
    assert_eq!(out.scalar, 4);
    assert_eq!(out.out_words, vec![18, 29]);
}

#[test]
fn qemu_machine_mode_reads_state_writes_out_base_and_effect_base_and_checks_overflow() {
    let words = [
        stub_ld(5, 10, 0),
        stub_ld(6, 10, 8),
        0x40d2_82b3u32,
        0x00d3_0333u32,
        stub_sd(16, 5, 0),
        stub_sd(16, 6, 8),
        stub_addi(7, 0, 1),
        stub_sd(17, 7, 0),
        stub_addi(7, 0, 100),
        stub_sd(17, 7, 8),
        stub_addi(7, 0, 200),
        stub_sd(17, 7, 16),
        stub_addi(7, 0, 300),
        stub_sd(17, 7, 24),
        stub_addi(7, 0, 2),
        stub_sd(17, 7, 32),
        stub_addi(7, 0, 7),
        stub_sd(17, 7, 40),
        stub_addi(7, 0, 8),
        stub_sd(17, 7, 48),
        stub_addi(7, 0, 9),
        stub_sd(17, 7, 56),
        stub_addi(10, 12, 0),
        0x00f7_05b3u32,
        stub_addi(12, 0, 2),
        RET,
    ];

    let out = run_machine_qemu(&words, &[500, 100], 0, [75, 11, 31], 2, 4)
        .expect("qemu-riscv64 machine run with EFFECT_BASE must succeed");
    assert_eq!(out.status, 0);
    assert_eq!(out.reply, 42);
    assert_eq!(out.post_state, vec![425, 175]);
    assert_eq!(
        out.effects,
        vec![
            EffectRecord {
                tag: 1,
                arg0: 100,
                arg1: 200,
                arg2: 300,
            },
            EffectRecord {
                tag: 2,
                arg0: 7,
                arg1: 8,
                arg2: 9,
            },
        ]
    );

    let overflow_err = run_machine_qemu(&words, &[500, 100], 0, [75, 11, 31], 2, 1)
        .expect_err("effect_count > max_effects MUST fail closed");
    assert_eq!(
        overflow_err,
        ElfError::EffectCountOverflow {
            returned: 2,
            max_effects: 1,
        }
    );

    let bad_max = build_static_elf64(
        &[RET],
        &[0],
        ElfMode::Machine {
            cmd: 0,
            args: [0, 0, 0],
            out_words: 1,
            max_effects: MAX_EFFECTS + 1,
        },
    )
    .expect_err("max_effects > MAX_EFFECTS must fail");
    assert!(matches!(bad_max, ElfError::InvalidInput { .. }));
}

#[test]
fn rejects_invalid_binary_sizes() {
    assert!(decode_program_bytes(&[]).is_err());
    assert!(decode_program_bytes(&[1, 2, 3]).is_err());
    let too_big = vec![0u8; (MAX_PROGRAM_WORDS + 1) * 4];
    assert!(decode_program_bytes(&too_big).is_err());
}

#[test]
fn rejects_system_opcode_0x73_ecall_ebreak_csr() {
    for bad_word in [0x0000_0073u32, 0x0010_0073u32, 0x3000_2573u32] {
        let bytes = encode_program_bytes(&[0x0000_0513, bad_word, RET]);
        let err = decode_program_bytes(&bytes)
            .expect_err("decode_program_bytes must reject RV64 SYSTEM opcode 0x73");
        assert!(
            err.to_string().contains("0x73"),
            "unexpected error for 0x{bad_word:08x}: {err}"
        );

        let elf_err = build_static_elf64(
            &[bad_word, RET],
            &[1],
            ElfMode::Pure {
                meta_args: [1, 0, 0, 0, 0],
                out_words: 1,
                out_is_array: false,
            },
        )
        .expect_err("build_static_elf64 must reject RV64 SYSTEM opcode 0x73");
        assert!(
            elf_err.to_string().contains("0x73"),
            "unexpected ELF error for 0x{bad_word:08x}: {elf_err}"
        );
    }
}

#[test]
fn elf_header_page_is_read_only_and_write_to_ro_init_table_faults_on_qemu() {
    let elf = build_static_elf64(
        &[RET],
        &[1],
        ElfMode::Pure {
            meta_args: [1, 0, 0, 0, 0],
            out_words: 1,
            out_is_array: false,
        },
    )
    .expect("build_static_elf64 must succeed");

    let e_phnum = u16::from_le_bytes(elf[56..58].try_into().unwrap());
    assert_eq!(e_phnum, 5);

    let phdr_flags = |idx: usize| -> u32 {
        let off = 64 + idx * 56;
        u32::from_le_bytes(elf[off + 4..off + 8].try_into().unwrap())
    };
    let phdr_vaddr = |idx: usize| -> u64 {
        let off = 64 + idx * 56;
        u64::from_le_bytes(elf[off + 16..off + 24].try_into().unwrap())
    };
    let phdr_size = |idx: usize| -> u64 {
        let off = 64 + idx * 56;
        u64::from_le_bytes(elf[off + 32..off + 40].try_into().unwrap())
    };

    assert_eq!((phdr_flags(0), phdr_vaddr(0), phdr_size(0)), (4, 0x3fff_f000, 0x1000));
    assert_eq!((phdr_flags(1), phdr_vaddr(1), phdr_size(1)), (6, 0x4000_0000, 0x10000));
    assert_eq!((phdr_flags(2), phdr_vaddr(2), phdr_size(2)), (5, 0x8000_0000, 0x1000));
    assert_eq!((phdr_flags(3), phdr_vaddr(3), phdr_size(3)), (1, 0x8000_1000, 0x1000));
    assert_eq!(phdr_flags(4), 1);
    assert_eq!(phdr_size(4), 0x1000);
    assert!((STUB_VADDR_MIN..STUB_VADDR_MAX_EXCL).contains(&phdr_vaddr(4)));
    assert_eq!(phdr_vaddr(4) % 0x1000, 0);

    for ro_off in [INIT_OUT_BYTES_OFF, INIT_EFF_BYTES_OFF] {
        let overwrite_hdr = [stub_sd(10, 0, ro_off), RET];
        let err = run_pure_qemu(&overwrite_hdr, &[42], 0)
            .expect_err("write to read-only ELF header page MUST fault");
        assert!(
            matches!(err, ElfError::QemuFailed { .. }),
            "expected QemuFailed on read-only header write at offset {ro_off}, got: {err:?}"
        );
    }
}

#[test]
fn audit_l10_run_command_with_timeout_caps_stdout_and_stderr() {
    let sh = std::ffi::OsStr::new("/bin/sh");
    let args = [
        std::ffi::OsStr::new("-c"),
        std::ffi::OsStr::new("dd if=/dev/zero bs=4096 count=50 2>/dev/null; exit 0"),
    ];
    match run_command_with_timeout(sh, &args, Duration::from_secs(5)) {
        Ok(out) => assert_eq!(out.len(), (MAX_QEMU_OUTPUT_BYTES + 1) as usize),
        Err(ElfError::QemuFailed { stderr, .. }) => {
            assert!(stderr.len() <= MAX_QEMU_OUTPUT_BYTES as usize);
        }
        other => panic!("unexpected result: {other:?}"),
    }

    let err_args = [
        std::ffi::OsStr::new("-c"),
        std::ffi::OsStr::new(
            "dd if=/dev/zero bs=4096 count=50 2>/dev/null | tr '\\0' 'x' >&2; exit 1",
        ),
    ];
    let err = run_command_with_timeout(sh, &err_args, Duration::from_secs(5))
        .expect_err("non-zero exit must fail");
    match err {
        ElfError::QemuFailed { stderr, .. } => {
            assert!(
                stderr.len() <= MAX_QEMU_OUTPUT_BYTES as usize,
                "stderr length {} exceeded cap {}",
                stderr.len(),
                MAX_QEMU_OUTPUT_BYTES
            );
        }
        other => panic!("expected QemuFailed, got {other:?}"),
    }
}

#[test]
fn audit_i_m5_run_compiler_qemu_ignores_clobbered_caller_saved_x12() {
    // Valid Stage-2 compiler (`CompilerSound`) that clobbers caller-saved `x12 = 999`,
    // writes `42` into `OUT_BASE[0]`, sets `x10 = 0` (ok) and `x11 = 1` (1 output word),
    // and returns. `run_machine_qemu(..., max_effects = 0)` MUST reject with EffectCountOverflow,
    // while `run_compiler_qemu` MUST succeed cleanly!
    let words = [
        stub_addi(5, 0, 42),   // t0 = 42
        stub_sd(16, 5, 0),     // OUT_BASE[0] = 42
        stub_addi(10, 0, 0),   // x10 = 0 (status ok)
        stub_addi(11, 0, 1),   // x11 = 1 (out_len = 1)
        stub_addi(12, 0, 999), // x12 = 999 (caller-saved scratch clobber!)
        RET,
    ];

    let mach_err = run_machine_qemu(&words, &[7], 0, [0, 0, 0], 1, 0)
        .expect_err("run_machine_qemu with max_effects=0 must reject x12=999");
    assert_eq!(
        mach_err,
        ElfError::EffectCountOverflow {
            returned: 999,
            max_effects: 0,
        }
    );

    let comp_out = run_compiler_qemu(&words, &[7])
        .expect("run_compiler_qemu MUST ignore caller-saved x12 per CompilerSound");
    assert_eq!(comp_out.status, 0);
    assert_eq!(comp_out.out_len, 1);
    assert_eq!(comp_out.out_words[0], 42);
}

#[test]
fn audit_j2_h1_v3_extended_ram_entropy_base_load_succeeds_and_v2_traps() {
    // Binary: `ld x10, 0(x17); ret` reading the first entropy word from `V3_ENTROPY_BASE = 0x40014000`
    let words = [stub_ld(10, 17, 0), RET];
    let expected_word = 0x1234_5678_9abc_def0u64;

    // 1. Under v3 extended RAM (`0x4000_0000..0x4003_0000`, `x17 = V3_ENTROPY_BASE`), succeeds cleanly!
    let v3_out = run_pure_v3_entropy_qemu(
        &words,
        &[0],
        [1, 0, 0, 0, 0],
        &[expected_word, 0xfeed_face_cafe_babe],
        1,
        false,
    )
    .expect("v3 extended RAM load from V3_ENTROPY_BASE = 0x40014000 MUST succeed on qemu-riscv64");
    assert_eq!(v3_out.scalar, expected_word);

    // 2. Under v2 64 KiB RAM (`0x4000_0000..0x4001_0000`), loading `0x40014000` MUST STILL TRAP!
    let oob_words = [
        ((0x40014u32) << 12) | (5 << 7) | 0x37, // lui t0, 0x40014 (t0 = 0x4001_4000)
        stub_ld(10, 5, 0),                      // ld x10, 0(t0) -> SIGSEGV under v2 RAM_END!
        RET,
    ];
    let v2_err = run_pure_qemu_v2(&oob_words, &[0], [1, 0, 0, 0, 0], 1, false)
        .expect_err("v2 64 KiB RAM MUST trap on load at 0x40014000");
    assert!(
        matches!(v2_err, ElfError::QemuFailed { .. }),
        "expected QemuFailed trap on v2 OOB load, got: {v2_err:?}"
    );
}
