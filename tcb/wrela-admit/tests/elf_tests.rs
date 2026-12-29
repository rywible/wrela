use std::collections::BTreeSet;
use std::fs;
use std::os::unix::fs::PermissionsExt;
use std::os::unix::process::ExitStatusExt;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Duration;
use wrela_admit::elf::*;
use wrela_admit::sha256::hmac_sha256;

static ELF_TEST_SEQ: AtomicU64 = AtomicU64::new(0);

fn fresh_temp_dir(tag: &str) -> PathBuf {
    let seq = ELF_TEST_SEQ.fetch_add(1, Ordering::Relaxed);
    let d = std::env::temp_dir().join(format!(
        "wrela_admit_elf_{tag}_{}_{seq}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&d);
    fs::create_dir_all(&d).unwrap();
    d
}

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
    let out = run_pure_qemu_meta(&words, &[10, 20, 3, 4], [2, 2, 5, 0, 0], 2, true)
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

    assert_eq!(
        (phdr_flags(0), phdr_vaddr(0), phdr_size(0)),
        (4, 0x3fff_f000, 0x1000)
    );
    assert_eq!(
        (phdr_flags(1), phdr_vaddr(1), phdr_size(1)),
        (6, 0x4000_0000, 0x10000)
    );
    assert_eq!(
        (phdr_flags(2), phdr_vaddr(2), phdr_size(2)),
        (5, 0x8000_0000, 0x1000)
    );
    assert_eq!(
        (phdr_flags(3), phdr_vaddr(3), phdr_size(3)),
        (1, 0x8000_1000, 0x1000)
    );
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
fn audit_l10_seccomp_bwrap_caps_output_and_enforces_timeout() {
    // 1. Live infinite loop (`jal x0, 0`) MUST hit `ElfError::QemuTimeout` cleanly.
    let loop_elf = build_static_elf64(
        &[0x0000_006f],
        &[0],
        ElfMode::Pure {
            meta_args: [1, 0, 0, 0, 0],
            out_words: 1,
            out_is_array: false,
        },
    )
    .expect("build loop ELF");
    let to_err = exec_raw_elf_in_seccomp_bwrap(
        &loop_elf,
        QEMU_RISCV64_CPU_FLAGS_SCALAR_NO_ZKR,
        Duration::from_millis(400),
    )
    .expect_err("infinite loop MUST time out");
    assert!(
        matches!(to_err, ElfError::QemuTimeout { .. }),
        "expected QemuTimeout, got {to_err:?}"
    );

    // 2. Patch code page to spam > 64 KiB via `write(fd, RAM_BASE, 4096)` x 24 then `exit(code)`;
    //    `exec_raw_elf_in_seccomp_bwrap` MUST cap captured stdout and stderr.
    let build_spam = |fd: i32, exit_code: i32| -> Vec<u8> {
        let mut patched = build_static_elf64(
            &[0x0000_0013; 16],
            &[0],
            ElfMode::Pure {
                meta_args: [1, 0, 0, 0, 0],
                out_words: 1,
                out_is_array: false,
            },
        )
        .expect("build spam ELF");
        const ECALL: u32 = 0x0000_0073;
        // t0 = 24; loop: write(fd, 0x40000000, 4096); t0 -= 1; bne t0, x0, -24; exit(code)
        let spam_words = [
            stub_addi(5, 0, 24),                                // 0: t0 = 24
            stub_addi(10, 0, fd),                               // 4: a0 = fd
            ((RAM_BASE >> 12) as u32) << 12 | (11 << 7) | 0x37, // 8: lui a1, 0x40000
            (1u32 << 12) | (12 << 7) | 0x37,                    // 12: lui a2, 1 (4096 bytes)
            stub_addi(17, 0, 64),                               // 16: a7 = __NR_write
            ECALL,                                              // 20: write(fd, RAM_BASE, 4096)
            stub_addi(5, 5, -1),                                // 24: t0 -= 1
            0xfe02_94e3u32,                                     // 28: bne t0, x0, -24 (PC=4)
            stub_addi(10, 0, exit_code),                        // 32: a0 = exit_code
            stub_addi(17, 0, 93),                               // 36: a7 = __NR_exit
            ECALL,                                              // 40: exit(exit_code)
        ];
        let code_off = (ELF_HDR_SIZE + RAM_SIZE) as usize;
        for (i, &w) in spam_words.iter().enumerate() {
            patched[code_off + i * 4..code_off + (i + 1) * 4].copy_from_slice(&w.to_le_bytes());
        }
        patched
    };

    match exec_raw_elf_in_seccomp_bwrap(
        &build_spam(1, 0),
        QEMU_RISCV64_CPU_FLAGS_SCALAR_NO_ZKR,
        Duration::from_secs(5),
    ) {
        Ok(out) => assert_eq!(out.len(), (MAX_QEMU_OUTPUT_BYTES + 1) as usize),
        Err(ElfError::QemuFailed { stderr, .. }) => {
            assert!(stderr.len() <= MAX_QEMU_OUTPUT_BYTES as usize);
        }
        other => panic!("unexpected stdout spam result: {other:?}"),
    }

    match exec_raw_elf_in_seccomp_bwrap(
        &build_spam(2, 1),
        QEMU_RISCV64_CPU_FLAGS_SCALAR_NO_ZKR,
        Duration::from_secs(5),
    ) {
        Err(ElfError::QemuFailed { stderr, .. }) => {
            assert!(
                stderr.len() <= MAX_QEMU_OUTPUT_BYTES as usize,
                "stderr len {} exceeded cap {}",
                stderr.len(),
                MAX_QEMU_OUTPUT_BYTES
            );
        }
        other => panic!("expected QemuFailed on stderr spam, got: {other:?}"),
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
fn audit_extended_ram_entropy_base_load_succeeds_and_base_traps() {
    // Binary: `ld x10, 0(x17); ret` reading the first entropy word from `EXT_ENTROPY_BASE = 0x40014000`
    let words = [stub_ld(10, 17, 0), RET];
    let expected_word = 0x1234_5678_9abc_def0u64;

    // 1. Under extended RAM (`0x4000_0000..0x4003_0000`, `x17 = EXT_ENTROPY_BASE`), succeeds cleanly!
    let ext_out = run_pure_ext_entropy_qemu(
        &words,
        &[0],
        [1, 0, 0, 0, 0],
        &[expected_word, 0xfeed_face_cafe_babe],
        1,
        false,
    )
    .expect("extended RAM load from EXT_ENTROPY_BASE = 0x40014000 MUST succeed on qemu-riscv64");
    assert_eq!(ext_out.scalar, expected_word);

    // 2. Under base 64 KiB RAM (`0x4000_0000..0x4001_0000`), loading `0x40014000` MUST STILL TRAP!
    let oob_words = [
        ((0x40014u32) << 12) | (5 << 7) | 0x37, // lui t0, 0x40014 (t0 = 0x4001_4000)
        stub_ld(10, 5, 0),                      // ld x10, 0(t0) -> SIGSEGV under base RAM_END!
        RET,
    ];
    let base_err = run_pure_qemu_meta(&oob_words, &[0], [1, 0, 0, 0, 0], 1, false)
        .expect_err("base 64 KiB RAM MUST trap on load at 0x40014000");
    assert!(
        matches!(base_err, ElfError::QemuFailed { .. }),
        "expected QemuFailed trap on base OOB load, got: {base_err:?}"
    );
}

#[test]
fn seccomp_bpf_blocks_live_jop_stub_ecall_syscalls_and_writes_zero_files() {
    // Verify BPF program builds cleanly in pure safe Rust and encodes valid 8-byte sock_filter entries.
    let bpf = build_qemu_seccomp_bpf().expect("build_qemu_seccomp_bpf must succeed");
    assert!(!bpf.is_empty());
    assert_eq!(bpf.len() % 8, 0);

    // Construct a baseline valid ELF carrying "/tmp/pwned\0" in IN_BASE (x10), then patch
    // the candidate code page directly (bypassing static `decode_program_bytes`) to simulate
    // a JOP / STUB_ECALL hijack issuing forbidden Linux syscalls directly via RV64 `ecall`.
    let path_word0 = u64::from_le_bytes(*b"/tmp/pwn");
    let path_word1 = u64::from_le_bytes(*b"ed\0\0\0\0\0\0");
    let base_elf = build_static_elf64(
        &[0x0000_0013; 16],
        &[path_word0, path_word1],
        ElfMode::Pure {
            meta_args: [2, 0, 0, 0, 0],
            out_words: 1,
            out_is_array: false,
        },
    )
    .expect("baseline ELF must build");
    let code_file_off = (ELF_HDR_SIZE + RAM_SIZE) as usize;
    const ECALL: u32 = 0x0000_0073;

    let exploits: [(&str, Vec<u32>); 4] = [
        (
            "openat(AT_FDCWD, /tmp/pwned, O_CREAT|O_WRONLY, 0644)",
            vec![
                stub_addi(11, 10, 0),    // a1 = pathname (IN_BASE)
                stub_addi(10, 0, -100),  // a0 = AT_FDCWD
                stub_addi(12, 0, 0x41),  // a2 = O_CREAT | O_WRONLY
                stub_addi(13, 0, 0o644), // a3 = mode 0644
                stub_addi(17, 0, 56),    // a7 = __NR_openat (RISC-V)
                ECALL,
                RET,
            ],
        ),
        (
            "socket(AF_INET, SOCK_STREAM, 0)",
            vec![
                stub_addi(10, 0, 2),   // a0 = AF_INET
                stub_addi(11, 0, 1),   // a1 = SOCK_STREAM
                stub_addi(12, 0, 0),   // a2 = 0
                stub_addi(17, 0, 198), // a7 = __NR_socket (RISC-V)
                ECALL,
                RET,
            ],
        ),
        (
            "unlinkat(AT_FDCWD, /tmp/pwned, 0)",
            vec![
                stub_addi(11, 10, 0),   // a1 = pathname
                stub_addi(10, 0, -100), // a0 = AT_FDCWD
                stub_addi(12, 0, 0),    // a2 = 0
                stub_addi(17, 0, 35),   // a7 = __NR_unlinkat (RISC-V)
                ECALL,
                RET,
            ],
        ),
        (
            "mkdirat(AT_FDCWD, /tmp/pwned, 0755)",
            vec![
                stub_addi(11, 10, 0),    // a1 = pathname
                stub_addi(10, 0, -100),  // a0 = AT_FDCWD
                stub_addi(12, 0, 0o755), // a2 = mode
                stub_addi(17, 0, 34),    // a7 = __NR_mkdirat (RISC-V)
                ECALL,
                RET,
            ],
        ),
    ];

    let _ = fs::remove_file("/tmp/pwned");
    for (label, words) in exploits {
        let mut patched = base_elf.clone();
        for (i, &w) in words.iter().enumerate() {
            let off = code_file_off + i * 4;
            patched[off..off + 4].copy_from_slice(&w.to_le_bytes());
        }
        let err = exec_raw_elf_in_seccomp_bwrap(
            &patched,
            QEMU_RISCV64_CPU_FLAGS_SCALAR_NO_ZKR,
            Duration::from_secs(5),
        )
        .expect_err(&format!("{label} MUST be killed by bwrap --seccomp 0"));
        match err {
            ElfError::QemuFailed { exit_code, .. } => {
                // SIGSYS = 31 -> bwrap exits 128 + 31 = 159 (or signal death -> None),
                // SIGILL = 4 -> 132.
                assert!(
                    matches!(exit_code, None | Some(159) | Some(132)),
                    "{label}: expected SIGSYS (159/None) or SIGILL (132), got exit_code={exit_code:?}"
                );
            }
            other => panic!("{label}: expected QemuFailed(SIGSYS/SIGILL), got {other:?}"),
        }
        assert!(
            !std::path::Path::new("/tmp/pwned").exists(),
            "{label}: host /tmp/pwned must NOT exist"
        );
    }
}

#[test]
fn zkr_fp_fallthrough_stub_jump_pf_x_randomization_and_rvc_sigill() {
    let nop: u32 = 0x0000_0013;
    let seed_x10: u32 = (0x015 << 20) | (0x1 << 12) | (10 << 7) | 0x73;

    // 1. Zkr `seed` rejected on deterministic paths, accepted ONLY with allow_zkr=true.
    let seed_bytes = encode_program_bytes(&[seed_x10, RET]);
    assert!(decode_program_bytes(&seed_bytes).is_err());
    let seed_words = decode_program_bytes_with_zkr(&seed_bytes, true).unwrap();
    assert!(run_pure_qemu(&seed_words, &[0], 0).is_err());
    let ent = run_pure_qemu_with_zkr(&seed_words, &[0], 0, true).unwrap();
    assert_eq!(ent & 0xffff_0000, 0x8000_0000);

    // 2. Unmodeled scalar/vector FP opcodes rejected regardless of allow_zkr.
    for bad_fp in [
        (0x2 << 12) | 0x07,
        (0x3 << 12) | 0x07,
        (0x2 << 12) | 0x27,
        (0x3 << 12) | 0x27,
        (0x01 << 25) | 0x53,
        0x43,
        (0x1 << 12) | 0x57,
        (0x5 << 12) | 0x57,
    ] {
        assert!(is_forbidden_fp_word(bad_fp));
        let raw = encode_program_bytes(&[bad_fp, RET]);
        assert!(decode_program_bytes(&raw).is_err());
        assert!(decode_program_bytes_with_zkr(&raw, true).is_err());
    }

    // 3. 1020-word NOP fallthrough hits UNIMP_GUARD_WORD and traps cleanly.
    let fallthrough_1020 = vec![nop; MAX_PROGRAM_WORDS];
    assert!(run_pure_qemu(&fallthrough_1020, &[1, 2, 3], 0).is_err());

    // 4. Static JAL / B-type jumps into >= HALT_ADDR + 4 rejected statically.
    let mut prog_jal = vec![nop; MAX_PROGRAM_WORDS];
    prog_jal[MAX_PROGRAM_WORDS - 1] = (12u32 << 21) | 0x6f;
    assert!(
        build_static_elf64(
            &prog_jal,
            &[0],
            ElfMode::Pure {
                meta_args: [1, 0, 0, 0, 0],
                out_words: 1,
                out_is_array: false,
            },
        )
        .is_err()
    );

    // 5. CSPRNG stub randomization + PF_X-only HALT & stub pages + zero STUB_ECALL in code/HALT.
    let mut stub_vaddrs = BTreeSet::new();
    for _ in 0..8 {
        let elf = build_static_elf64(
            &[RET],
            &[1],
            ElfMode::Pure {
                meta_args: [1, 0, 0, 0, 0],
                out_words: 1,
                out_is_array: false,
            },
        )
        .unwrap();
        let phdr3_off = 64 + 3 * 56;
        let halt_flags = u32::from_le_bytes(elf[phdr3_off + 4..phdr3_off + 8].try_into().unwrap());
        let halt_file_off =
            u64::from_le_bytes(elf[phdr3_off + 8..phdr3_off + 16].try_into().unwrap()) as usize;
        assert_eq!(halt_flags, 1);
        for chunk in elf[0x11000..halt_file_off + 0x1000].as_chunks::<4>().0 {
            assert_ne!(u32::from_le_bytes(*chunk), 0x0000_0073);
        }
        let phdr4_off = 64 + 4 * 56;
        let stub_flags = u32::from_le_bytes(elf[phdr4_off + 4..phdr4_off + 8].try_into().unwrap());
        let stub_vaddr =
            u64::from_le_bytes(elf[phdr4_off + 16..phdr4_off + 24].try_into().unwrap());
        assert_eq!(stub_flags, 1);
        assert!((STUB_VADDR_MIN..STUB_VADDR_MAX_EXCL).contains(&stub_vaddr));
        stub_vaddrs.insert(stub_vaddr);
    }
    assert!(stub_vaddrs.len() >= 2);

    // 6. RVC smuggling rejected statically AND traps with SIGILL on QEMU c=false.
    let tmp_dir = fresh_temp_dir("rvc_smuggle");
    let base_elf = build_static_elf64(
        &[nop, nop, RET],
        &[0],
        ElfMode::Pure {
            meta_args: [1, 0, 0, 0, 0],
            out_words: 1,
            out_is_array: false,
        },
    )
    .unwrap();
    let code_file_off = (ELF_HDR_SIZE + RAM_SIZE) as usize;
    for (idx, words) in [
        [0x0073_0001u32, 0x0001_0000, RET],
        [0x2573_0001u32, 0x0001_c000, RET],
    ]
    .iter()
    .enumerate()
    {
        assert!(is_compressed_rvc_word(words[0]));
        assert!(decode_program_bytes(&encode_program_bytes(words)).is_err());
        let mut patched = base_elf.clone();
        for (wi, &w) in words.iter().enumerate() {
            let off = code_file_off + wi * 4;
            patched[off..off + 4].copy_from_slice(&w.to_le_bytes());
        }
        let elf_path = tmp_dir.join(format!("smuggle_{idx}.elf"));
        fs::write(&elf_path, &patched).unwrap();
        fs::set_permissions(&elf_path, fs::Permissions::from_mode(0o700)).unwrap();
        let out = Command::new("qemu-riscv64")
            .args(["-cpu", QEMU_RISCV64_CPU_FLAGS])
            .arg(&elf_path)
            .output()
            .expect("spawn qemu-riscv64");
        assert!(!out.status.success());
        assert!(out.status.signal() == Some(4) || out.status.code() == Some(132));
    }
    let _ = fs::remove_dir_all(&tmp_dir);

    // 7. RFC 2104 HMAC-SHA256 vector.
    assert_eq!(
        hmac_sha256(&[0x0bu8; 20], b"Hi There").to_hex(),
        "b0344c61d8db38535ca8afceaf0bf12b881dc200c9833da726e9376c2e32cff7"
    );
}

#[test]
fn extended_abi_parity_x18_bytes_out_public_out_and_secret_state_regions() {
    // 1. Byte-for-byte address parity with `WrelaCore.Constitution.{SpecBridge,ExtendedSpec}`.
    assert_eq!(EXT_RAM_END, 0x4003_0000);
    assert_eq!(EXT_INIT_SP, 0x4002_fff0);
    assert_eq!(EXT_ENTROPY_BASE, 0x4001_4000);
    assert_eq!(EXT_BYTES_OUT_BASE, 0x4001_8000);
    assert_eq!(PUBLIC_OUT_BASE, 0x4001_c000);
    assert_eq!(SECRET_STATE_BASE, 0x4002_0000);
    assert_eq!(EXT_SCRATCH_BASE, 0x4002_4000);
    const {
        assert!(EXT_ENTROPY_BASE + 0x4000 <= EXT_BYTES_OUT_BASE);
        assert!(EXT_BYTES_OUT_BASE + 0x4000 <= PUBLIC_OUT_BASE);
        assert!(PUBLIC_OUT_BASE + 0x4000 <= SECRET_STATE_BASE);
        assert!(SECRET_STATE_BASE + 0x4000 <= EXT_SCRATCH_BASE);
    }
    assert!((EXT_SCRATCH_BASE..EXT_RAM_END).contains(&EXT_INIT_SP));

    let lui = |rd: u32, imm20: u32| ((imm20 & 0x000f_ffff) << 12) | ((rd & 0x1f) << 7) | 0x37;
    let sw_byte = |rs1: u32, rs2: u32, imm12: i32| {
        let u = (imm12 as u32) & 0xfff;
        ((u >> 5) << 25) | ((rs2 & 0x1f) << 20) | ((rs1 & 0x1f) << 15) | ((u & 0x1f) << 7) | 0x23
    };

    // 2. Pure extended entropy ABI: verify `x2 == EXT_INIT_SP`, `x17 == EXT_ENTROPY_BASE`,
    //    and `x18 == entropy.len()` register-for-register against `ExtendedSpec.initExtPureState`!
    let pure_reg_probe = [
        stub_sd(16, 2, 0),    // OUT[0] = x2 (EXT_INIT_SP)
        stub_sd(16, 17, 8),   // OUT[1] = x17 (EXT_ENTROPY_BASE)
        stub_sd(16, 18, 16),  // OUT[2] = x18 (entropy.len())
        stub_ld(5, 17, 8),    // t0 = entropy[1]
        stub_sd(16, 5, 24),   // OUT[3] = entropy[1]
        stub_addi(10, 18, 0), // scalar return = x18
        RET,
    ];
    let ent = [
        0x1111_2222_3333_4444u64,
        0xaaaa_bbbb_cccc_dddd,
        0x9999_8888_7777_6666,
    ];
    let pure_out = run_pure_ext_entropy_qemu(&pure_reg_probe, &[0], [1, 0, 0, 0, 0], &ent, 4, true)
        .expect("extended pure entropy probe must succeed");
    assert_eq!(pure_out.scalar, 3);
    assert_eq!(
        pure_out.out_words,
        vec![EXT_INIT_SP, EXT_ENTROPY_BASE, 3, 0xaaaa_bbbb_cccc_dddd]
    );

    // 3. Pure extended `EXT_BYTES_OUT_BASE` (`0x4001_8000`) length-prefixed payload + `x2 == EXT_INIT_SP`!
    let bytes_prog = [
        lui(5, (EXT_BYTES_OUT_BASE >> 12) as u32), // t0 = EXT_BYTES_OUT_BASE
        stub_addi(6, 0, 3),                        // t1 = 3 bytes
        stub_sd(5, 6, 0),                          // *(u64*)BYTES_OUT_BASE = 3
        stub_addi(6, 0, b'o' as i32),
        sw_byte(5, 6, 8),
        stub_addi(6, 0, b'k' as i32),
        sw_byte(5, 6, 9),
        stub_addi(6, 0, b'!' as i32),
        sw_byte(5, 6, 10),
        stub_addi(10, 2, 0), // return x2 (EXT_INIT_SP)
        RET,
    ];
    let bytes_out = run_pure_ext_bytes_qemu(&bytes_prog, &[0], [0; 5], None, 16)
        .expect("EXT_BYTES_OUT_BASE run must succeed");
    assert_eq!(bytes_out.scalar, EXT_INIT_SP);
    assert_eq!(bytes_out.out_bytes, b"ok!");
    let cap_err = run_pure_ext_bytes_qemu(&bytes_prog, &[0], [0; 5], None, 2)
        .expect_err("length > bytes_out_cap must fail closed");
    assert_eq!(
        cap_err,
        ElfError::BadOutputLength {
            expected: 2,
            actual: 3
        }
    );

    // 4. Extended Machine disjoint `PUBLIC_OUT_BASE` (`0x4001_c000`) + `SECRET_STATE_BASE` (`0x4002_0000`)
    //    + `x18 == EXT_ENTROPY_BASE` + `x19 == entropy.len()` + `x2 == INIT_SP`!
    const CANARY: u64 = 0x5EC7_E700_CAFE_BABE;
    let ext_mach_prog = [
        lui(25, (PUBLIC_OUT_BASE >> 12) as u32), // s9  = PUBLIC_OUT_BASE
        lui(26, (SECRET_STATE_BASE >> 12) as u32), // s10 = SECRET_STATE_BASE
        stub_sd(25, 2, 0),                       // PUBLIC_OUT[0] = x2 (INIT_SP)
        stub_sd(25, 18, 8),                      // PUBLIC_OUT[1] = x18 (EXT_ENTROPY_BASE)
        stub_sd(25, 19, 16),                     // PUBLIC_OUT[2] = x19 (entropy.len())
        stub_ld(5, 18, 0),                       // t0 = entropy[0]
        stub_sd(25, 5, 24),                      // PUBLIC_OUT[3] = entropy[0]
        stub_ld(6, 10, 0),                       // t1 = IN_BASE[0] (secret canary)
        stub_sd(26, 6, 0),                       // SECRET_STATE[0] = secret canary
        stub_sd(26, 13, 8),                      // SECRET_STATE[1] = a0
        stub_addi(10, 0, 0),                     // status = 0 (ok)
        stub_addi(11, 0, 77),                    // reply = 77
        stub_addi(12, 0, 0),                     // effects = 0
        RET,
    ];
    let em = run_ext_machine_qemu(
        &ext_mach_prog,
        &[CANARY],
        0,
        [0x1234_5678, 0, 0],
        4,
        2,
        0,
        Some(&[0xfeed_face]),
        false,
    )
    .expect("ExtMachine disjoint region run must succeed");
    assert_eq!(em.status, 0);
    assert_eq!(em.reply, 77);
    assert_eq!(
        em.public_out,
        vec![INIT_SP, EXT_ENTROPY_BASE, 1, 0xfeed_face]
    );
    assert!(!em.public_out.contains(&CANARY));
    let mut expected_sec = Vec::new();
    expected_sec.extend_from_slice(&CANARY.to_le_bytes());
    expected_sec.extend_from_slice(&0x1234_5678u64.to_le_bytes());
    assert_eq!(em.secret_state_bytes, expected_sec);
}

fn encode_jal(rd: u32, imm21: i32) -> u32 {
    let u = (imm21 as u32) & 0x1f_ffff;
    (((u >> 20) & 1) << 31)
        | (((u >> 1) & 0x3ff) << 21)
        | (((u >> 11) & 1) << 20)
        | (((u >> 12) & 0xff) << 12)
        | ((rd & 0x1f) << 7)
        | 0x6f
}

fn encode_beq_x0_x0(imm13: i32) -> u32 {
    let u = (imm13 as u32) & 0x1fff;
    (((u >> 12) & 1) << 31)
        | (((u >> 5) & 0x3f) << 25)
        | (((u >> 1) & 0xf) << 8)
        | (((u >> 11) & 1) << 7)
        | 0x63
}

#[test]
fn profile_aware_elf_layout_branch_guard_and_live_execution_for_16m_and_64m() {
    let nop: u32 = 0x0000_0013;

    // 1. Exact layout constant parity with WrelaCore.TargetMachine.
    assert_eq!(
        Rv64ElfProfile::from_target("rv64im").unwrap(),
        Rv64ElfProfile::Standard64k
    );
    assert_eq!(
        Rv64ElfProfile::from_target("rv64im_standard_16m").unwrap(),
        Rv64ElfProfile::Standard16m
    );
    assert_eq!(
        Rv64ElfProfile::from_target("rv64im_bulk_64m").unwrap(),
        Rv64ElfProfile::Bulk64m
    );
    assert!(Rv64ElfProfile::from_target("rv64im_unknown").is_err());

    assert_eq!(Rv64ElfProfile::Standard16m.ram_size(), 0x0100_0000);
    assert_eq!(Rv64ElfProfile::Standard16m.code_page_size(), 0x0004_0000);
    assert_eq!(Rv64ElfProfile::Standard16m.code_seg_size(), 0x0004_1000);
    assert_eq!(Rv64ElfProfile::Standard16m.halt_addr(), 0x8004_0000);
    assert_eq!(Rv64ElfProfile::Standard16m.out_base(), 0x4040_0000);
    assert_eq!(Rv64ElfProfile::Standard16m.effect_base(), 0x4080_0000);
    assert_eq!(Rv64ElfProfile::Standard16m.init_sp(), 0x40ff_fff0);
    assert_eq!(Rv64ElfProfile::Standard16m.max_program_words(), 65_536);

    assert_eq!(Rv64ElfProfile::Bulk64m.ram_size(), 0x0400_0000);
    assert_eq!(Rv64ElfProfile::Bulk64m.code_page_size(), 0x0010_0000);
    assert_eq!(Rv64ElfProfile::Bulk64m.code_seg_size(), 0x0010_1000);
    assert_eq!(Rv64ElfProfile::Bulk64m.halt_addr(), 0x8010_0000);
    assert_eq!(Rv64ElfProfile::Bulk64m.out_base(), 0x4100_0000);
    assert_eq!(Rv64ElfProfile::Bulk64m.effect_base(), 0x4200_0000);
    assert_eq!(Rv64ElfProfile::Bulk64m.init_sp(), 0x43ff_fff0);
    assert_eq!(Rv64ElfProfile::Bulk64m.max_program_words(), 262_144);

    let pure_mode = ElfMode::Pure {
        meta_args: [1, 0, 0, 0, 0],
        out_words: 3,
        out_is_array: true,
    };

    // 2. Standard16m: 1,280-word binary (> 1,020 MAX_PROGRAM_WORDS) jumping from PC=0x8000_0000
    //    directly into 0x8000_1008 (word 1,026, inside old Standard64k halt page!), probing
    //    x1 (halt_addr), x2 (init_sp), x16 (out_base), and returning via RET at word 1,279!
    let mut prog_16m = vec![nop; 1_280];
    prog_16m[0] = encode_jal(0, 1_026 * 4); // target = 0x8000_1008!
    prog_16m[1_026] = stub_sd(16, 1, 0); // OUT[0] = x1 (0x8004_0000)
    prog_16m[1_027] = stub_sd(16, 2, 8); // OUT[1] = x2 (0x40ff_fff0)
    prog_16m[1_028] = stub_sd(16, 16, 16); // OUT[2] = x16 (0x4040_0000)
    prog_16m[1_029] = stub_ld(10, 10, 0); // x10 = IN_BASE[0]
    prog_16m[1_030] = stub_addi(10, 10, 16); // x10 += 16
    prog_16m[1_279] = RET;

    // Standard64k MUST reject 1,280 words.
    assert!(
        build_static_elf64_for_profile(
            Rv64ElfProfile::Standard64k,
            &prog_16m,
            &[42],
            pure_mode,
            false,
        )
        .is_err()
    );

    // Standard16m builds cleanly with exact PHDRs and executes live on QEMU!
    let elf_16m = build_static_elf64_for_profile(
        Rv64ElfProfile::Standard16m,
        &prog_16m,
        &[42],
        pure_mode,
        false,
    )
    .expect("Standard16m 1,280-word ELF build must succeed");
    assert_eq!(u16::from_le_bytes(elf_16m[56..58].try_into().unwrap()), 5);
    let read_phdr = |elf: &[u8], idx: usize| -> (u32, u64, u64) {
        let off = 64 + idx * 56;
        (
            u32::from_le_bytes(elf[off + 4..off + 8].try_into().unwrap()),
            u64::from_le_bytes(elf[off + 16..off + 24].try_into().unwrap()),
            u64::from_le_bytes(elf[off + 40..off + 48].try_into().unwrap()),
        )
    };
    assert_eq!(read_phdr(&elf_16m, 1), (6, RAM_BASE, 0x0100_0000));
    assert_eq!(read_phdr(&elf_16m, 2), (5, CODE_BASE, 0x0004_0000));
    assert_eq!(read_phdr(&elf_16m, 3), (1, 0x8004_0000, 0x0000_1000));

    match run_verified_binary_for_profile(
        Rv64ElfProfile::Standard16m,
        &prog_16m,
        &[42],
        pure_mode,
        false,
    )
    .expect("Standard16m 1,280-word binary must execute live on QEMU")
    {
        VerifiedRunOutput::Pure(out) => {
            assert_eq!(out.scalar, 58);
            assert_eq!(out.out_words, vec![0x8004_0000, 0x40ff_fff0, 0x4040_0000]);
        }
        VerifiedRunOutput::Machine(_) => unreachable!(),
    }

    // 3. Bulk64m: 65,537-word binary (1 word over Standard16m ceiling!), jumping into
    //    0x8004_0008 (word 65,538? no, word 65,536 is 0x8004_0000; let's use 65,545 words
    //    and jump to word 65,538 = 0x8004_0008 inside old Standard16m halt page!).
    let mut prog_64m = vec![nop; 65_545];
    prog_64m[0] = encode_jal(0, 65_538 * 4); // target = 0x8004_0008!
    prog_64m[65_538] = stub_sd(16, 1, 0); // OUT[0] = x1 (0x8010_0000)
    prog_64m[65_539] = stub_sd(16, 2, 8); // OUT[1] = x2 (0x43ff_fff0)
    prog_64m[65_540] = stub_sd(16, 16, 16); // OUT[2] = x16 (0x4100_0000)
    prog_64m[65_541] = stub_ld(10, 10, 0); // x10 = IN_BASE[0]
    prog_64m[65_542] = stub_addi(10, 10, 64); // x10 += 64
    prog_64m[65_544] = RET;

    // Standard16m MUST reject 65,537 words (1-word OOB).
    let oob_16m = vec![nop; STANDARD_16M_MAX_PROGRAM_WORDS + 1];
    assert!(
        build_static_elf64_for_profile(
            Rv64ElfProfile::Standard16m,
            &oob_16m,
            &[1],
            pure_mode,
            false,
        )
        .is_err()
    );

    // Bulk64m builds cleanly (6 PHDRs including PF_X launch page at 0x7fff_f000) and executes live!
    let elf_64m = build_static_elf64_for_profile(
        Rv64ElfProfile::Bulk64m,
        &prog_64m,
        &[100],
        pure_mode,
        false,
    )
    .expect("Bulk64m 65,545-word ELF build must succeed");
    assert_eq!(u16::from_le_bytes(elf_64m[56..58].try_into().unwrap()), 6);
    assert_eq!(read_phdr(&elf_64m, 1), (6, RAM_BASE, 0x0400_0000));
    assert_eq!(read_phdr(&elf_64m, 2), (5, CODE_BASE, 0x0010_0000));
    assert_eq!(read_phdr(&elf_64m, 3), (1, 0x8010_0000, 0x0000_1000));
    assert_eq!(read_phdr(&elf_64m, 5), (1, 0x7fff_f000, 0x0000_1000));

    match run_verified_binary_for_profile(
        Rv64ElfProfile::Bulk64m,
        &prog_64m,
        &[100],
        pure_mode,
        false,
    )
    .expect("Bulk64m 65,545-word binary must execute live on QEMU")
    {
        VerifiedRunOutput::Pure(out) => {
            assert_eq!(out.scalar, 164);
            assert_eq!(out.out_words, vec![0x8010_0000, 0x43ff_fff0, 0x4100_0000]);
        }
        VerifiedRunOutput::Machine(_) => unreachable!(),
    }

    // Bulk64m MUST reject 262,145 words (1-word OOB).
    let oob_64m = vec![nop; BULK_64M_MAX_PROGRAM_WORDS + 1];
    assert!(
        build_static_elf64_for_profile(Rv64ElfProfile::Bulk64m, &oob_64m, &[1], pure_mode, false)
            .is_err()
    );

    // 4. Profile-aware halt-page branch guard: [halt_addr + 4, code_base + code_seg_size)
    //    rejected on EVERY profile, while exact halt_addr is allowed!
    for profile in [
        Rv64ElfProfile::Standard64k,
        Rv64ElfProfile::Standard16m,
        Rv64ElfProfile::Bulk64m,
    ] {
        let last_idx = profile.max_program_words() - 1;
        let last_pc = CODE_BASE + (last_idx as u64) * 4;
        let disp_to_halt = (profile.halt_addr() as i64 - last_pc as i64) as i32;
        let disp_to_halt_plus_4 = (profile.halt_addr() as i64 + 4 - last_pc as i64) as i32;
        let disp_to_seg_end_m4 =
            ((CODE_BASE + profile.code_seg_size() - 4) as i64 - last_pc as i64) as i32;

        // Exact halt_addr branch is allowed.
        let mut ok_halt = vec![nop; profile.max_program_words()];
        ok_halt[last_idx] = encode_jal(0, disp_to_halt);
        build_static_elf64_for_profile(profile, &ok_halt, &[0], pure_mode, false)
            .unwrap_or_else(|e| panic!("{profile:?} JAL to exact halt_addr must be allowed: {e}"));

        // JAL to halt_addr + 4 MUST be rejected.
        let mut bad_jal_start = vec![nop; profile.max_program_words()];
        bad_jal_start[last_idx] = encode_jal(0, disp_to_halt_plus_4);
        let err1 = build_static_elf64_for_profile(profile, &bad_jal_start, &[0], pure_mode, false)
            .expect_err("JAL to halt_addr + 4 MUST be rejected");
        assert!(err1.to_string().contains("protected trampoline address"));

        // JAL to code_base + code_seg_size - 4 MUST be rejected.
        let mut bad_jal_end = vec![nop; profile.max_program_words()];
        bad_jal_end[last_idx] = encode_jal(0, disp_to_seg_end_m4);
        let err2 = build_static_elf64_for_profile(profile, &bad_jal_end, &[0], pure_mode, false)
            .expect_err("JAL to end of halt page MUST be rejected");
        assert!(err2.to_string().contains("protected trampoline address"));

        // B-type branch (`beq x0, x0, disp_to_halt_plus_4`) to halt_addr + 4 MUST be rejected.
        let mut bad_b = vec![nop; profile.max_program_words()];
        bad_b[last_idx] = encode_beq_x0_x0(disp_to_halt_plus_4);
        let err3 = build_static_elf64_for_profile(profile, &bad_b, &[0], pure_mode, false)
            .expect_err("B-type branch to halt_addr + 4 MUST be rejected");
        assert!(err3.to_string().contains("protected trampoline address"));
    }

    // 5. Bulk64m extra launch page [0x7fff_f000, 0x8000_0000) is also guarded against static jumps.
    let bad_bulk_launch = [encode_jal(0, -8), RET]; // PC=0x8000_0000 -> 0x7fff_fff8
    let err_lp = build_static_elf64_for_profile(
        Rv64ElfProfile::Bulk64m,
        &bad_bulk_launch,
        &[0],
        pure_mode,
        false,
    )
    .expect_err("Bulk64m JAL into 0x7fff_fff8 launch pad MUST be rejected");
    assert!(err_lp.to_string().contains("protected trampoline address"));
}
