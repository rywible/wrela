use super::*;

const RET: u32 = 0x0000_8067; // jalr x0, ra, 0

#[test]
fn qemu_pure_mode_reads_in_base_len_and_extra_arg() {
    // Computes: a0 = IN_BASE[0] + IN_BASE[1] + a1 (len) + a2 (extra_arg)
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
    // Concatenated inputs in IN_BASE: xs=[10, 20], ys=[3, 4]
    // meta_args: x11 = 2 (len xs), x12 = 2 (len ys), x13 = 5 (scalar bias)
    // Computes OUT_BASE[0] = xs[0] + ys[0] + x13 = 18, OUT_BASE[1] = xs[1] + ys[1] + x13 = 29
    // and returns x10 = x11 + x12 = 4.
    let words = [
        stub_ld(5, 10, 0),    // t0 = xs[0]
        stub_ld(6, 10, 16),   // t1 = ys[0]
        0x0062_82b3u32,       // add t0, t0, t1
        0x00d2_82b3u32,       // add t0, t0, a3 (x13)
        stub_sd(16, 5, 0),    // OUT_BASE[0] = t0
        stub_ld(5, 10, 8),    // t0 = xs[1]
        stub_ld(6, 10, 24),   // t1 = ys[1]
        0x0062_82b3u32,       // add t0, t0, t1
        0x00d2_82b3u32,       // add t0, t0, a3 (x13)
        stub_sd(16, 5, 8),    // OUT_BASE[1] = t0
        0x00c5_8533u32,       // add a0, a1, a2 (2 + 2 = 4)
        RET,
    ];
    let out = run_pure_qemu_v2(&words, &[10, 20, 3, 4], [2, 2, 5, 0, 0], 2, true)
        .expect("multi-array pure array-output run must succeed");
    assert_eq!(out.scalar, 4);
    assert_eq!(out.out_words, vec![18, 29]);
}

#[test]
fn qemu_machine_mode_reads_state_writes_out_base_and_effect_base_and_checks_overflow() {
    // Reads pre-state [s0, s1] from IN_BASE (x10),
    // writes post-state [s0 - a3, s1 + a3] to OUT_BASE (x16),
    // writes 2 EffectRecords to EFFECT_BASE (x17):
    //   effect 0: (tag=1, arg0=100, arg1=200, arg2=300)
    //   effect 1: (tag=2, arg0=7,   arg1=8,   arg2=9)
    // returns x10 (status) = 0, x11 (reply) = a4 + a5, x12 (effect_count) = 2.
    let words = [
        stub_ld(5, 10, 0),      // t0 = s0
        stub_ld(6, 10, 8),      // t1 = s1
        0x40d2_82b3u32,         // sub t0, t0, a3
        0x00d3_0333u32,         // add t1, t1, a3
        stub_sd(16, 5, 0),      // OUT_BASE[0] = t0
        stub_sd(16, 6, 8),      // OUT_BASE[1] = t1
        // Effect 0 at EFFECT_BASE + 0..32
        stub_addi(7, 0, 1),
        stub_sd(17, 7, 0),
        stub_addi(7, 0, 100),
        stub_sd(17, 7, 8),
        stub_addi(7, 0, 200),
        stub_sd(17, 7, 16),
        stub_addi(7, 0, 300),
        stub_sd(17, 7, 24),
        // Effect 1 at EFFECT_BASE + 32..64
        stub_addi(7, 0, 2),
        stub_sd(17, 7, 32),
        stub_addi(7, 0, 7),
        stub_sd(17, 7, 40),
        stub_addi(7, 0, 8),
        stub_sd(17, 7, 48),
        stub_addi(7, 0, 9),
        stub_sd(17, 7, 56),
        // Return registers: a0 = cmd (a2), a1 = a4 + a5, a2 = 2
        stub_addi(10, 12, 0),
        0x00f7_05b3u32,         // add a1, a4, a5
        stub_addi(12, 0, 2),    // effect_count = 2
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

    // Fail closed when binary returns effect_count (2) > max_effects (1)!
    let overflow_err = run_machine_qemu(&words, &[500, 100], 0, [75, 11, 31], 2, 1)
        .expect_err("effect_count > max_effects MUST fail closed");
    assert_eq!(
        overflow_err,
        ElfError::EffectCountOverflow {
            returned: 2,
            max_effects: 1,
        }
    );

    // Reject max_effects > MAX_EFFECTS (64) at build time!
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

    // Verify e_phnum == 3 and exact PT_LOAD permissions/ranges:
    //   PT_LOAD 0: PF_R (4), [0x3ffff000, 0x40000000)
    //   PT_LOAD 1: PF_R|PF_W (6), [0x40000000, 0x40010000)
    //   PT_LOAD 2: PF_R|PF_X (5), [0x80000000, 0x80002000)
    let e_phnum = u16::from_le_bytes(elf[56..58].try_into().unwrap());
    assert_eq!(e_phnum, 3);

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
    assert_eq!((phdr_flags(2), phdr_vaddr(2), phdr_size(2)), (5, 0x8000_0000, 0x2000));

    // Attempt to overwrite `INIT_OUT_BYTES_OFF` and `INIT_EFF_BYTES_OFF` in the RO ELF header page
    // via `sd x0, offset(a0); ret` -> MUST fault with SIGSEGV on qemu-riscv64!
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
    // Emit 200 KiB of zeros on stdout -> must be capped at MAX_QEMU_OUTPUT_BYTES + 1!
    let sh = std::ffi::OsStr::new("/bin/sh");
    let args = [
        std::ffi::OsStr::new("-c"),
        std::ffi::OsStr::new("dd if=/dev/zero bs=4096 count=50 2>/dev/null; exit 0"),
    ];
    // Command may either succeed (capped) or get SIGPIPE once reader closes after cap.
    match run_command_with_timeout(sh, &args, Duration::from_secs(5)) {
        Ok(out) => assert_eq!(out.len(), (MAX_QEMU_OUTPUT_BYTES + 1) as usize),
        Err(ElfError::QemuFailed { stderr, .. }) => {
            assert!(stderr.len() <= MAX_QEMU_OUTPUT_BYTES as usize);
        }
        other => panic!("unexpected result: {other:?}"),
    }

    // Emit 200 KiB on stderr and exit 1 -> stderr in QemuFailed must be capped at 64 KiB!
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
