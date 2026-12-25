use std::fmt;
use std::fs::{self, OpenOptions};
use std::io::{Read, Write};
use std::os::unix::fs::OpenOptionsExt;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};
use std::thread;
use std::time::{Duration, Instant};

use wrela_spec::MAX_PROGRAM_WORDS;

/// Flat-memory RV64IM ABI constants matching `wrela/GRAMMAR.md` (v2).
pub const ELF_HDR_VADDR: u64 = 0x3fff_f000;
pub const ELF_HDR_SIZE: u64 = 0x0000_1000;
pub const RAM_BASE: u64 = 0x4000_0000;
pub const RAM_SIZE: u64 = 0x0001_0000;
pub const IN_BASE: u64 = 0x4000_0000;
pub const OUT_BASE: u64 = 0x4000_4000;
pub const EFFECT_BASE: u64 = 0x4000_6000;
pub const SCRATCH_BASE: u64 = 0x4000_8000;
pub const INIT_SP: u64 = 0x4000_fff0;
pub const RAM_END: u64 = 0x4001_0000;

pub const CODE_BASE: u64 = 0x8000_0000;
pub const START_ADDR: u64 = 0x8000_0ff0;
pub const HALT_ADDR: u64 = 0x8000_1000;
pub const BOOTSTRAP_ADDR: u64 = 0x8000_10f0;
pub const CODE_SEG_SIZE: u64 = 0x0000_2000;

pub const MAX_INPUT_WORDS: usize = 1024;
pub const MAX_OUTPUT_WORDS: usize = 1024;
pub const MAX_EFFECTS: usize = 64;

// Offsets inside the read-only (`PF_R`) ELF header page [0x3ffff000, 0x40000000), strictly below RAM_BASE.
// Addressed from t0 = 0x40000000 using signed 12-bit offsets [-0x800, -0x7a8].
const INIT_TABLE_FILE_OFF: usize = 0x0800; // vaddr 0x3ffff800 == RAM_BASE - 0x800
const INIT_RA_OFF: i32 = -0x800;
const INIT_SP_OFF: i32 = -0x7f8;
const INIT_A0_OFF: i32 = -0x7f0;
const INIT_A1_OFF: i32 = -0x7e8;
const INIT_A2_OFF: i32 = -0x7e0;
const INIT_A3_OFF: i32 = -0x7d8;
const INIT_A4_OFF: i32 = -0x7d0;
const INIT_A5_OFF: i32 = -0x7c8;
const INIT_A6_OFF: i32 = -0x7c0;
const INIT_A7_OFF: i32 = -0x7b8;
const INIT_OUT_BYTES_OFF: i32 = -0x7b0;
const INIT_EFF_BYTES_OFF: i32 = -0x7a8;
// Halt trampoline saves final (a0, a1, a2) into writable RAM at IN_BASE (0x40000000..0x40000018),
// which is unused after the candidate reaches HALT_ADDR and disjoint from OUT_BASE (0x40004000)
// and EFFECT_BASE (0x40006000).
const RET_SAVE_A0_OFF: i32 = 0x0;
const RET_SAVE_A1_OFF: i32 = 0x8;
const RET_SAVE_A2_OFF: i32 = 0x10;

const DEFAULT_QEMU_TIMEOUT: Duration = Duration::from_secs(10);
const MAX_QEMU_OUTPUT_BYTES: u64 = 64 * 1024;

static TMP_ELF_SEQ: AtomicU64 = AtomicU64::new(0);

/// Canonical 4-word outbound effect record read from `EFFECT_BASE` (`0x40006000`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct EffectRecord {
    pub tag: u64,
    pub arg0: u64,
    pub arg1: u64,
    pub arg2: u64,
}

/// Execution ABI mode for wrapping raw verified RV64IM words in a static ELF64 image.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ElfMode {
    Pure {
        meta_args: [u64; 5],
        out_words: usize,
        out_is_array: bool,
    },
    Machine {
        cmd: u64,
        args: [u64; 3],
        out_words: usize,
        max_effects: usize,
    },
}

/// Decoded output returned by executing a pure binary on `qemu-riscv64`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PureRunOutput {
    pub scalar: u64,
    pub out_words: Vec<u64>,
}

/// Decoded output returned by executing a stateful machine or composite binary on `qemu-riscv64`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MachineRunOutput {
    pub status: u64,
    pub reply: u64,
    pub post_state: Vec<u64>,
    pub effects: Vec<EffectRecord>,
}

/// Unified execution output returned by `run_verified_binary`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum VerifiedRunOutput {
    Pure(PureRunOutput),
    Machine(MachineRunOutput),
}

/// Error returned when validating raw RV64IM binaries, building ELF64 images, or running QEMU.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ElfError {
    InvalidBinary { message: String },
    InvalidInput { message: String },
    Io { path: Option<PathBuf>, message: String },
    QemuFailed { exit_code: Option<i32>, stderr: String },
    QemuTimeout { timeout_ms: u64 },
    BadOutputLength { expected: usize, actual: usize },
    EffectCountOverflow { returned: u64, max_effects: usize },
}

impl fmt::Display for ElfError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::InvalidBinary { message } => write!(f, "invalid RV64IM binary: {message}"),
            Self::InvalidInput { message } => write!(f, "invalid ABI input: {message}"),
            Self::Io {
                path: Some(p),
                message,
            } => write!(f, "I/O error at {}: {message}", p.display()),
            Self::Io {
                path: None,
                message,
            } => write!(f, "I/O error: {message}"),
            Self::QemuFailed { exit_code, stderr } => write!(
                f,
                "qemu-riscv64 exited unsuccessfully (code={exit_code:?}): {stderr}"
            ),
            Self::QemuTimeout { timeout_ms } => {
                write!(f, "qemu-riscv64 timed out after {timeout_ms} ms")
            }
            Self::BadOutputLength { expected, actual } => write!(
                f,
                "qemu-riscv64 output length mismatch: expected {expected} bytes, got {actual}"
            ),
            Self::EffectCountOverflow {
                returned,
                max_effects,
            } => write!(
                f,
                "binary returned effect_count ({returned}) exceeding max_effects ({max_effects})"
            ),
        }
    }
}

impl std::error::Error for ElfError {}

/// Parses raw little-endian 32-bit RV64IM instruction words from bytes at a boundary.
pub fn decode_program_bytes(bytes: &[u8]) -> Result<Vec<u32>, ElfError> {
    if bytes.is_empty() {
        return Err(ElfError::InvalidBinary {
            message: "program binary is empty".to_string(),
        });
    }
    if !bytes.len().is_multiple_of(4) {
        return Err(ElfError::InvalidBinary {
            message: format!(
                "program binary length ({} bytes) is not a multiple of 4",
                bytes.len()
            ),
        });
    }
    let word_count = bytes.len() / 4;
    if word_count > MAX_PROGRAM_WORDS {
        return Err(ElfError::InvalidBinary {
            message: format!(
                "program length ({word_count} words) exceeds ABI limit ({MAX_PROGRAM_WORDS} words)"
            ),
        });
    }
    let (chunks, rem) = bytes.as_chunks::<4>();
    debug_assert!(rem.is_empty());
    let mut words = Vec::with_capacity(word_count);
    for (idx, &chunk) in chunks.iter().enumerate() {
        let word = u32::from_le_bytes(chunk);
        if (word & 0x7f) == 0x73 {
            return Err(ElfError::InvalidBinary {
                message: format!(
                    "program word {idx} (0x{word:08x}) uses forbidden RV64 SYSTEM opcode 0x73 (ecall/ebreak/CSR)"
                ),
            });
        }
        words.push(word);
    }
    Ok(words)
}

/// Reads and validates a raw RV64IM binary file (`prog.bin`).
pub fn read_program_file(path: &Path) -> Result<(Vec<u8>, Vec<u32>), ElfError> {
    let bytes = fs::read(path).map_err(|e| ElfError::Io {
        path: Some(path.to_path_buf()),
        message: e.to_string(),
    })?;
    let words = decode_program_bytes(&bytes)?;
    Ok((bytes, words))
}

#[cfg(test)]
/// Encodes validated RV64IM instruction words back into canonical little-endian bytes.
pub fn encode_program_bytes(words: &[u32]) -> Vec<u8> {
    let mut out = Vec::with_capacity(words.len() * 4);
    for &w in words {
        out.extend_from_slice(&w.to_le_bytes());
    }
    out
}

// Fixed RV64I trampoline word helpers — used ONLY for the tiny static ELF64 bootstrap
// and Linux SYS_write / SYS_exit halt trampoline, NEVER to re-encode candidate programs.
const fn stub_lui(rd: u32, imm20: u32) -> u32 {
    ((imm20 & 0x000f_ffff) << 12) | ((rd & 0x1f) << 7) | 0x37
}

const fn stub_addi(rd: u32, rs1: u32, imm12: i32) -> u32 {
    (((imm12 as u32) & 0x0fff) << 20) | ((rs1 & 0x1f) << 15) | ((rd & 0x1f) << 7) | 0x13
}

const fn stub_ld(rd: u32, rs1: u32, imm12: i32) -> u32 {
    (((imm12 as u32) & 0x0fff) << 20)
        | ((rs1 & 0x1f) << 15)
        | (0x3 << 12)
        | ((rd & 0x1f) << 7)
        | 0x03
}

const fn stub_sd(rs1: u32, rs2: u32, imm12: i32) -> u32 {
    let u = (imm12 as u32) & 0x0fff;
    ((u >> 5) << 25)
        | ((rs2 & 0x1f) << 20)
        | ((rs1 & 0x1f) << 15)
        | (0x3 << 12)
        | ((u & 0x1f) << 7)
        | 0x23
}

const fn stub_jal(rd: u32, imm21: i32) -> u32 {
    let u = (imm21 as u32) & 0x001f_ffff;
    let b20 = (u >> 20) & 0x1;
    let b10_1 = (u >> 1) & 0x3ff;
    let b11 = (u >> 11) & 0x1;
    let b19_12 = (u >> 12) & 0xff;
    (b20 << 31) | (b10_1 << 21) | (b11 << 20) | (b19_12 << 12) | ((rd & 0x1f) << 7) | 0x6f
}

const STUB_ECALL: u32 = 0x0000_0073;

fn put_u16(buf: &mut [u8], off: usize, v: u16) {
    buf[off..off + 2].copy_from_slice(&v.to_le_bytes());
}

fn put_u32(buf: &mut [u8], off: usize, v: u32) {
    buf[off..off + 4].copy_from_slice(&v.to_le_bytes());
}

fn put_u64(buf: &mut [u8], off: usize, v: u64) {
    buf[off..off + 8].copy_from_slice(&v.to_le_bytes());
}

/// Builds a minimal static RV64IM ELF64 executable matching the exact Wrela v2 flat-memory ABI.
///
/// Memory layout (3 `PT_LOAD` segments):
/// - `PT_LOAD` 0 (`PF_R` read-only, offset `0x0000`, vaddr `0x3ffff000`, size `0x1000`):
///   ELF64 header + 3 phdrs + read-only ABI init register table (`0x3ffff800`).
///   Any guest write to `0x3ffff000..0x40000000` traps with SIGSEGV.
/// - `PT_LOAD` 1 (`PF_R | PF_W`, offset `0x1000`, vaddr `0x40000000`, size `0x10000`):
///   `IN_BASE` (`0x40000000..0x40004000`), `OUT_BASE` (`0x40004000..0x40006000`),
///   `EFFECT_BASE` (`0x40006000..0x40008000`), `SCRATCH_BASE` (`0x40008000..0x40010000`).
/// - `PT_LOAD` 2 (`PF_R | PF_X`, offset `0x11000`, vaddr `0x80000000`, size `0x2000`):
///   candidate RV64IM words verbatim at `CODE_BASE` (`0x80000000..0x80000ff0`),
///   `_start` (`0x80000ff0`), `HALT_ADDR` (`0x80001000`), bootstrap stub (`0x800010f0`).
pub fn build_static_elf64(
    words: &[u32],
    input_words: &[u64],
    mode: ElfMode,
) -> Result<Vec<u8>, ElfError> {
    if words.is_empty() || words.len() > MAX_PROGRAM_WORDS {
        return Err(ElfError::InvalidBinary {
            message: format!(
                "candidate word count {} outside valid ABI range 1..={MAX_PROGRAM_WORDS}",
                words.len()
            ),
        });
    }
    for (idx, &word) in words.iter().enumerate() {
        if (word & 0x7f) == 0x73 {
            return Err(ElfError::InvalidBinary {
                message: format!(
                    "candidate word {idx} (0x{word:08x}) uses forbidden RV64 SYSTEM opcode 0x73 (ecall/ebreak/CSR)"
                ),
            });
        }
    }
    if input_words.len() > MAX_INPUT_WORDS {
        return Err(ElfError::InvalidInput {
            message: format!(
                "input word count {} exceeds MAX_LEN ({MAX_INPUT_WORDS})",
                input_words.len()
            ),
        });
    }
    match mode {
        ElfMode::Pure {
            out_words,
            out_is_array,
            ..
        } => {
            if out_is_array && out_words > MAX_OUTPUT_WORDS {
                return Err(ElfError::InvalidInput {
                    message: format!(
                        "pure output word count {out_words} exceeds MAX_OUTPUT_WORDS ({MAX_OUTPUT_WORDS})"
                    ),
                });
            }
        }
        ElfMode::Machine {
            out_words,
            max_effects,
            ..
        } => {
            if out_words > MAX_OUTPUT_WORDS {
                return Err(ElfError::InvalidInput {
                    message: format!(
                        "output word count {out_words} exceeds MAX_OUTPUT_WORDS ({MAX_OUTPUT_WORDS})"
                    ),
                });
            }
            if max_effects > MAX_EFFECTS {
                return Err(ElfError::InvalidInput {
                    message: format!(
                        "max_effects ({max_effects}) exceeds ABI limit MAX_EFFECTS ({MAX_EFFECTS})"
                    ),
                });
            }
        }
    }

    const {
        assert!(RAM_BASE - ELF_HDR_VADDR == ELF_HDR_SIZE);
        assert!(RAM_END - RAM_BASE == RAM_SIZE);
        assert!(OUT_BASE < EFFECT_BASE && EFFECT_BASE < SCRATCH_BASE);
        assert!(EFFECT_BASE + (MAX_EFFECTS as u64) * 32 <= SCRATCH_BASE);
        assert!(INIT_SP >= SCRATCH_BASE && INIT_SP < RAM_END);
    }

    let hdr_len = ELF_HDR_SIZE as usize;
    let ram_len = RAM_SIZE as usize;
    let code_file_off = hdr_len + ram_len;
    let rx_len = CODE_SEG_SIZE as usize;
    let mut image = vec![0u8; code_file_off + rx_len];

    // -----------------------------------------------------------------------
    // ELF64 header (64 bytes at offset 0x0000, vaddr 0x3ffff000)
    // -----------------------------------------------------------------------
    image[0..4].copy_from_slice(b"\x7fELF");
    image[4] = 2; // ELFCLASS64
    image[5] = 1; // ELFDATA2LSB
    image[6] = 1; // EV_CURRENT
    image[7] = 0; // ELFOSABI_NONE
    put_u16(&mut image, 16, 2); // e_type = ET_EXEC
    put_u16(&mut image, 18, 243); // e_machine = EM_RISCV
    put_u32(&mut image, 20, 1); // e_version = EV_CURRENT
    put_u64(&mut image, 24, START_ADDR); // e_entry = 0x80000ff0
    put_u64(&mut image, 32, 64); // e_phoff = 64
    put_u64(&mut image, 40, 0); // e_shoff = 0
    put_u32(&mut image, 48, 0); // e_flags = 0
    put_u16(&mut image, 52, 64); // e_ehsize = 64
    put_u16(&mut image, 54, 56); // e_phentsize = 56
    put_u16(&mut image, 56, 3); // e_phnum = 3
    put_u16(&mut image, 58, 0); // e_shentsize = 0
    put_u16(&mut image, 60, 0); // e_shnum = 0
    put_u16(&mut image, 62, 0); // e_shstrndx = 0

    // Program header 0: PT_LOAD R  [0x3ffff000, 0x40000000) at file offset 0x0000 (PF_R ONLY)
    write_phdr(&mut image, 64, 4, 0, ELF_HDR_VADDR, ELF_HDR_SIZE);
    // Program header 1: PT_LOAD RW [0x40000000, 0x40010000) at file offset 0x1000 (PF_R | PF_W)
    write_phdr(&mut image, 64 + 56, 6, ELF_HDR_SIZE, RAM_BASE, RAM_SIZE);
    // Program header 2: PT_LOAD RX [0x80000000, 0x80002000) at file offset 0x11000 (PF_R | PF_X)
    write_phdr(
        &mut image,
        64 + 112,
        5,
        ELF_HDR_SIZE + RAM_SIZE,
        CODE_BASE,
        CODE_SEG_SIZE,
    );

    // -----------------------------------------------------------------------
    // Initial ABI register table at 0x3ffff800 (file offset 0x0800, read-only)
    // -----------------------------------------------------------------------
    let (a1, a2, a3, a4, a5, a6, a7, out_bytes, eff_bytes) = match mode {
        ElfMode::Pure {
            meta_args,
            out_words,
            out_is_array,
        } => (
            meta_args[0],
            meta_args[1],
            meta_args[2],
            meta_args[3],
            meta_args[4],
            OUT_BASE,
            0u64,
            if out_is_array {
                (out_words as u64) * 8
            } else {
                0u64
            },
            0u64,
        ),
        ElfMode::Machine {
            cmd,
            args,
            out_words,
            max_effects,
        } => (
            input_words.len() as u64,
            cmd,
            args[0],
            args[1],
            args[2],
            OUT_BASE,
            EFFECT_BASE,
            (out_words as u64) * 8,
            (max_effects as u64) * 32,
        ),
    };
    let init_regs: [u64; 12] = [
        HALT_ADDR, // x1 (ra)
        INIT_SP,   // x2 (sp)
        IN_BASE,   // x10 (a0)
        a1,        // x11 (a1)
        a2,        // x12 (a2)
        a3,        // x13 (a3)
        a4,        // x14 (a4)
        a5,        // x15 (a5)
        a6,        // x16 (a6 = OUT_BASE)
        a7,        // x17 (a7 = 0 for Pure, EFFECT_BASE for Machine)
        out_bytes, // OUT_BASE byte count for halt dump
        eff_bytes, // EFFECT_BASE byte count for machine halt dump
    ];
    for (idx, &val) in init_regs.iter().enumerate() {
        put_u64(&mut image, INIT_TABLE_FILE_OFF + idx * 8, val);
    }

    // -----------------------------------------------------------------------
    // Input U64 words at IN_BASE = 0x40000000 (file offset 0x1000)
    // -----------------------------------------------------------------------
    let in_file_off = hdr_len;
    for (idx, &val) in input_words.iter().enumerate() {
        put_u64(&mut image, in_file_off + idx * 8, val);
    }

    // -----------------------------------------------------------------------
    // Candidate raw RV64IM words verbatim at CODE_BASE = 0x80000000 (file offset 0x11000)
    // -----------------------------------------------------------------------
    for (idx, &w) in words.iter().enumerate() {
        put_u32(&mut image, code_file_off + idx * 4, w);
    }

    // -----------------------------------------------------------------------
    // _start at START_ADDR = 0x80000ff0: JAL x0, BOOTSTRAP_ADDR - START_ADDR (+0x100)
    // -----------------------------------------------------------------------
    let start_file_off = code_file_off + (START_ADDR - CODE_BASE) as usize;
    let jump_to_bootstrap = (BOOTSTRAP_ADDR as i64 - START_ADDR as i64) as i32;
    put_u32(&mut image, start_file_off, stub_jal(0, jump_to_bootstrap));

    // -----------------------------------------------------------------------
    // Halt & stdout result trampoline at HALT_ADDR = 0x80001000
    // -----------------------------------------------------------------------
    let mut halt_stub = Vec::with_capacity(32);
    // t0 (x5) = 0x40000000 (RAM_BASE); save a0 (x10), a1 (x11), and a2 (x12) into writable RAM
    // at 0x40000000..0x40000018.
    halt_stub.push(stub_lui(5, (RAM_BASE >> 12) as u32));
    halt_stub.push(stub_sd(5, 10, RET_SAVE_A0_OFF));
    halt_stub.push(stub_sd(5, 11, RET_SAVE_A1_OFF));
    halt_stub.push(stub_sd(5, 12, RET_SAVE_A2_OFF));

    match mode {
        ElfMode::Pure {
            out_words,
            out_is_array,
            ..
        } => {
            // SYS_write(fd=1, buf=0x40000000, len=8) -> [a0]
            halt_stub.push(stub_addi(10, 0, 1));
            halt_stub.push(stub_addi(11, 5, RET_SAVE_A0_OFF));
            halt_stub.push(stub_addi(12, 0, 8));
            halt_stub.push(stub_addi(17, 0, 64));
            halt_stub.push(STUB_ECALL);

            if out_is_array && out_words > 0 {
                // Reload t0 = 0x40000000 defensively, then SYS_write(1, OUT_BASE, out_bytes)
                halt_stub.push(stub_lui(5, (RAM_BASE >> 12) as u32));
                halt_stub.push(stub_addi(10, 0, 1));
                halt_stub.push(stub_lui(11, (OUT_BASE >> 12) as u32));
                halt_stub.push(stub_ld(12, 5, INIT_OUT_BYTES_OFF));
                halt_stub.push(stub_addi(17, 0, 64));
                halt_stub.push(STUB_ECALL);
            }
        }
        ElfMode::Machine {
            out_words,
            max_effects,
            ..
        } => {
            // SYS_write(fd=1, buf=0x40000000, len=24) -> [a0=status, a1=reply, a2=effect_count]
            halt_stub.push(stub_addi(10, 0, 1));
            halt_stub.push(stub_addi(11, 5, RET_SAVE_A0_OFF));
            halt_stub.push(stub_addi(12, 0, 24));
            halt_stub.push(stub_addi(17, 0, 64));
            halt_stub.push(STUB_ECALL);

            if out_words > 0 {
                // Reload t0 = 0x40000000 defensively, then SYS_write(1, OUT_BASE, out_bytes)
                halt_stub.push(stub_lui(5, (RAM_BASE >> 12) as u32));
                halt_stub.push(stub_addi(10, 0, 1));
                halt_stub.push(stub_lui(11, (OUT_BASE >> 12) as u32));
                halt_stub.push(stub_ld(12, 5, INIT_OUT_BYTES_OFF));
                halt_stub.push(stub_addi(17, 0, 64));
                halt_stub.push(STUB_ECALL);
            }

            if max_effects > 0 {
                // Reload t0 = 0x40000000 defensively, then SYS_write(1, EFFECT_BASE, eff_bytes)
                halt_stub.push(stub_lui(5, (RAM_BASE >> 12) as u32));
                halt_stub.push(stub_addi(10, 0, 1));
                halt_stub.push(stub_lui(11, (EFFECT_BASE >> 12) as u32));
                halt_stub.push(stub_ld(12, 5, INIT_EFF_BYTES_OFF));
                halt_stub.push(stub_addi(17, 0, 64));
                halt_stub.push(STUB_ECALL);
            }
        }
    }
    // SYS_exit(0)
    halt_stub.push(stub_addi(10, 0, 0));
    halt_stub.push(stub_addi(17, 0, 93));
    halt_stub.push(STUB_ECALL);

    let max_halt_words = ((BOOTSTRAP_ADDR - HALT_ADDR) / 4) as usize;
    debug_assert!(halt_stub.len() <= max_halt_words);
    let halt_file_off = code_file_off + (HALT_ADDR - CODE_BASE) as usize;
    for (idx, &w) in halt_stub.iter().enumerate() {
        put_u32(&mut image, halt_file_off + idx * 4, w);
    }

    // -----------------------------------------------------------------------
    // Bootstrap stub at BOOTSTRAP_ADDR = 0x800010f0
    // Clears all non-ABI GPRs, loads ra/sp/a0..a7 from 0x3ffff800, jumps to CODE_BASE.
    // -----------------------------------------------------------------------
    let mut boot_stub = Vec::with_capacity(40);
    for reg in 3u32..=9u32 {
        boot_stub.push(stub_addi(reg, 0, 0));
    }
    for reg in 18u32..=31u32 {
        boot_stub.push(stub_addi(reg, 0, 0));
    }
    boot_stub.push(stub_lui(5, (RAM_BASE >> 12) as u32));
    boot_stub.push(stub_ld(1, 5, INIT_RA_OFF));
    boot_stub.push(stub_ld(2, 5, INIT_SP_OFF));
    boot_stub.push(stub_ld(10, 5, INIT_A0_OFF));
    boot_stub.push(stub_ld(11, 5, INIT_A1_OFF));
    boot_stub.push(stub_ld(12, 5, INIT_A2_OFF));
    boot_stub.push(stub_ld(13, 5, INIT_A3_OFF));
    boot_stub.push(stub_ld(14, 5, INIT_A4_OFF));
    boot_stub.push(stub_ld(15, 5, INIT_A5_OFF));
    boot_stub.push(stub_ld(16, 5, INIT_A6_OFF));
    boot_stub.push(stub_ld(17, 5, INIT_A7_OFF));
    boot_stub.push(stub_addi(5, 0, 0)); // clear t0 so every non-ABI register is 0

    let cur_pc = BOOTSTRAP_ADDR + (boot_stub.len() as u64) * 4;
    let back_offset = (CODE_BASE as i64 - cur_pc as i64) as i32;
    boot_stub.push(stub_jal(0, back_offset));

    let boot_file_off = code_file_off + (BOOTSTRAP_ADDR - CODE_BASE) as usize;
    for (idx, &w) in boot_stub.iter().enumerate() {
        put_u32(&mut image, boot_file_off + idx * 4, w);
    }

    Ok(image)
}

fn write_phdr(buf: &mut [u8], off: usize, p_flags: u32, p_offset: u64, p_vaddr: u64, p_size: u64) {
    put_u32(buf, off, 1); // p_type = PT_LOAD
    put_u32(buf, off + 4, p_flags);
    put_u64(buf, off + 8, p_offset);
    put_u64(buf, off + 16, p_vaddr);
    put_u64(buf, off + 24, p_vaddr); // p_paddr
    put_u64(buf, off + 32, p_size); // p_filesz
    put_u64(buf, off + 40, p_size); // p_memsz
    put_u64(buf, off + 48, 0x1000); // p_align
}

fn find_exe_on_path(bin: &str) -> Option<PathBuf> {
    let path_var = std::env::var_os("PATH")?;
    for dir in std::env::split_paths(&path_var) {
        let candidate = dir.join(bin);
        if candidate.is_file() {
            return Some(candidate);
        }
    }
    None
}

fn path_under_masked_dir(path: &Path) -> bool {
    const MASKED: &[&str] = &["/home", "/root", "/run", "/var", "/tmp"];
    MASKED.iter().any(|m| path.starts_with(m))
}

fn exec_elf_qemu(elf_bytes: &[u8], timeout: Duration) -> Result<Vec<u8>, ElfError> {
    let bwrap_bin = find_exe_on_path("bwrap").ok_or_else(|| ElfError::Io {
        path: None,
        message: "`bwrap` not found on PATH; refusing to execute qemu-riscv64 unsandboxed"
            .to_string(),
    })?;
    let qemu_bin = find_exe_on_path("qemu-riscv64").ok_or_else(|| ElfError::Io {
        path: None,
        message: "`qemu-riscv64` not found on PATH".to_string(),
    })?;

    let tmp_dir = std::env::temp_dir();
    let mut tmp_path = None;
    let mut file = None;
    for _ in 0..64 {
        let seq = TMP_ELF_SEQ.fetch_add(1, Ordering::Relaxed);
        let candidate = tmp_dir.join(format!("wrela_run_{}_{}.elf", std::process::id(), seq));
        match OpenOptions::new()
            .create_new(true)
            .write(true)
            .mode(0o700)
            .open(&candidate)
        {
            Ok(f) => {
                tmp_path = Some(candidate);
                file = Some(f);
                break;
            }
            Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => continue,
            Err(e) => {
                return Err(ElfError::Io {
                    path: Some(candidate),
                    message: e.to_string(),
                });
            }
        }
    }

    let tmp_path = tmp_path.ok_or_else(|| ElfError::Io {
        path: Some(tmp_dir),
        message: "failed to allocate unique temporary ELF file".to_string(),
    })?;
    let mut file = file.unwrap();

    if let Err(e) = file.write_all(elf_bytes) {
        drop(file);
        let _ = fs::remove_file(&tmp_path);
        return Err(ElfError::Io {
            path: Some(tmp_path),
            message: e.to_string(),
        });
    }
    // Close write handle before executing the ELF binary.
    drop(file);

    let mut bwrap_args: Vec<std::ffi::OsString> = vec![
        "--ro-bind".into(),
        "/".into(),
        "/".into(),
    ];
    for mask_dir in ["/home", "/root", "/run", "/run/user", "/var", "/tmp"] {
        if Path::new(mask_dir).exists() {
            bwrap_args.push("--tmpfs".into());
            bwrap_args.push(mask_dir.into());
        }
    }
    bwrap_args.extend([
        std::ffi::OsString::from("--dev"),
        "/dev".into(),
        "--proc".into(),
        "/proc".into(),
        "--clearenv".into(),
    ]);
    if path_under_masked_dir(&qemu_bin)
        && let Some(parent) = qemu_bin.parent()
    {
        bwrap_args.push("--ro-bind".into());
        bwrap_args.push(parent.as_os_str().to_os_string());
        bwrap_args.push(parent.as_os_str().to_os_string());
    }
    if let Ok(canon_qemu) = fs::canonicalize(&qemu_bin)
        && canon_qemu != qemu_bin
        && path_under_masked_dir(&canon_qemu)
        && let Some(parent) = canon_qemu.parent()
    {
        bwrap_args.push("--ro-bind".into());
        bwrap_args.push(parent.as_os_str().to_os_string());
        bwrap_args.push(parent.as_os_str().to_os_string());
    }
    bwrap_args.extend([
        std::ffi::OsString::from("--ro-bind"),
        tmp_path.as_os_str().to_os_string(),
        tmp_path.as_os_str().to_os_string(),
        "--setenv".into(),
        "PATH".into(),
        "/usr/bin:/bin".into(),
        "--unshare-all".into(),
        "--hostname".into(),
        "wrela-sandbox".into(),
        "--new-session".into(),
        "--die-with-parent".into(),
        "--".into(),
        qemu_bin.as_os_str().to_os_string(),
        tmp_path.as_os_str().to_os_string(),
    ]);

    let arg_refs: Vec<&std::ffi::OsStr> = bwrap_args.iter().map(|s| s.as_os_str()).collect();
    let result = run_command_with_timeout(bwrap_bin.as_os_str(), &arg_refs, timeout);
    let _ = fs::remove_file(&tmp_path);
    result
}

fn run_command_with_timeout(
    program: &std::ffi::OsStr,
    args: &[&std::ffi::OsStr],
    timeout: Duration,
) -> Result<Vec<u8>, ElfError> {
    let mut child = Command::new(program)
        .env_clear()
        .args(args)
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|e| ElfError::Io {
            path: None,
            message: format!("failed to spawn '{}': {e}", Path::new(program).display()),
        })?;

    let stdout_pipe = child.stdout.take().ok_or_else(|| ElfError::Io {
        path: None,
        message: "missing child stdout pipe".to_string(),
    })?;
    let stderr_pipe = child.stderr.take().ok_or_else(|| ElfError::Io {
        path: None,
        message: "missing child stderr pipe".to_string(),
    })?;

    let out_handle = thread::spawn(move || {
        let mut buf = Vec::new();
        let _ = stdout_pipe
            .take(MAX_QEMU_OUTPUT_BYTES + 1)
            .read_to_end(&mut buf);
        buf
    });
    let err_handle = thread::spawn(move || {
        let mut buf = Vec::new();
        let _ = stderr_pipe.take(MAX_QEMU_OUTPUT_BYTES).read_to_end(&mut buf);
        buf
    });

    let start = Instant::now();
    let status = loop {
        match child.try_wait() {
            Ok(Some(st)) => break st,
            Ok(None) => {
                if start.elapsed() >= timeout {
                    let _ = child.kill();
                    let _ = child.wait();
                    let _ = out_handle.join();
                    let _ = err_handle.join();
                    return Err(ElfError::QemuTimeout {
                        timeout_ms: timeout.as_millis() as u64,
                    });
                }
                thread::sleep(Duration::from_millis(5));
            }
            Err(e) => {
                let _ = child.kill();
                let _ = out_handle.join();
                let _ = err_handle.join();
                return Err(ElfError::Io {
                    path: None,
                    message: format!(
                        "error waiting on '{}': {e}",
                        Path::new(program).display()
                    ),
                });
            }
        }
    };

    let stdout = out_handle.join().unwrap_or_default();
    let stderr = err_handle.join().unwrap_or_default();

    if !status.success() {
        return Err(ElfError::QemuFailed {
            exit_code: status.code(),
            stderr: String::from_utf8_lossy(&stderr).into_owned(),
        });
    }

    Ok(stdout)
}

/// Executes verified raw RV64IM words inside `bwrap`-sandboxed `qemu-riscv64` with timeout
/// enforcement under the unified Wrela v2 flat-memory ABI (`Pure` or `Machine`/`Compose`).
pub fn run_verified_binary(
    words: &[u32],
    input_words: &[u64],
    mode: ElfMode,
) -> Result<VerifiedRunOutput, ElfError> {
    let elf = build_static_elf64(words, input_words, mode)?;
    let stdout = exec_elf_qemu(&elf, DEFAULT_QEMU_TIMEOUT)?;

    match mode {
        ElfMode::Pure {
            out_words,
            out_is_array,
            ..
        } => {
            let extra_bytes = if out_is_array { out_words * 8 } else { 0 };
            let expected = 8 + extra_bytes;
            if stdout.len() != expected {
                return Err(ElfError::BadOutputLength {
                    expected,
                    actual: stdout.len(),
                });
            }
            let scalar = u64::from_le_bytes(stdout[0..8].try_into().unwrap());
            let mut arr = Vec::with_capacity(if out_is_array { out_words } else { 0 });
            if out_is_array {
                for idx in 0..out_words {
                    let base = 8 + idx * 8;
                    arr.push(u64::from_le_bytes(stdout[base..base + 8].try_into().unwrap()));
                }
            }
            Ok(VerifiedRunOutput::Pure(PureRunOutput {
                scalar,
                out_words: arr,
            }))
        }
        ElfMode::Machine {
            out_words,
            max_effects,
            ..
        } => {
            let expected = 24 + out_words * 8 + max_effects * 32;
            if stdout.len() != expected {
                return Err(ElfError::BadOutputLength {
                    expected,
                    actual: stdout.len(),
                });
            }
            let status = u64::from_le_bytes(stdout[0..8].try_into().unwrap());
            let reply = u64::from_le_bytes(stdout[8..16].try_into().unwrap());
            let effect_count = u64::from_le_bytes(stdout[16..24].try_into().unwrap());
            if effect_count > max_effects as u64 {
                return Err(ElfError::EffectCountOverflow {
                    returned: effect_count,
                    max_effects,
                });
            }

            let mut post_state = Vec::with_capacity(out_words);
            for idx in 0..out_words {
                let base = 24 + idx * 8;
                post_state.push(u64::from_le_bytes(stdout[base..base + 8].try_into().unwrap()));
            }

            let eff_base = 24 + out_words * 8;
            let eff_len = effect_count as usize;
            let mut effects = Vec::with_capacity(eff_len);
            for idx in 0..eff_len {
                let rec_off = eff_base + idx * 32;
                effects.push(EffectRecord {
                    tag: u64::from_le_bytes(stdout[rec_off..rec_off + 8].try_into().unwrap()),
                    arg0: u64::from_le_bytes(
                        stdout[rec_off + 8..rec_off + 16].try_into().unwrap(),
                    ),
                    arg1: u64::from_le_bytes(
                        stdout[rec_off + 16..rec_off + 24].try_into().unwrap(),
                    ),
                    arg2: u64::from_le_bytes(
                        stdout[rec_off + 24..rec_off + 32].try_into().unwrap(),
                    ),
                });
            }

            Ok(VerifiedRunOutput::Machine(MachineRunOutput {
                status,
                reply,
                post_state,
                effects,
            }))
        }
    }
}

/// Executes raw RV64IM words in full v2 `Pure` mode on sandboxed `qemu-riscv64`.
pub fn run_pure_qemu_v2(
    words: &[u32],
    input_words: &[u64],
    meta_args: [u64; 5],
    out_words: usize,
    out_is_array: bool,
) -> Result<PureRunOutput, ElfError> {
    match run_verified_binary(
        words,
        input_words,
        ElfMode::Pure {
            meta_args,
            out_words,
            out_is_array,
        },
    )? {
        VerifiedRunOutput::Pure(out) => Ok(out),
        VerifiedRunOutput::Machine(_) => unreachable!("Pure mode always yields Pure output"),
    }
}

/// Convenience wrapper for single-array scalar `Pure` execution on sandboxed `qemu-riscv64`.
pub fn run_pure_qemu(words: &[u32], xs: &[u64], extra_arg: u64) -> Result<u64, ElfError> {
    let out = run_pure_qemu_v2(words, xs, [xs.len() as u64, extra_arg, 0, 0, 0], 1, false)?;
    Ok(out.scalar)
}

/// Executes raw RV64IM words in `Machine` / `Compose` mode on sandboxed `qemu-riscv64`, returning
/// `(a0 = status, a1 = reply, OUT_BASE[0..out_words], EFFECT_BASE[0..a2])`.
pub fn run_machine_qemu(
    words: &[u32],
    state_words: &[u64],
    cmd: u64,
    args: [u64; 3],
    out_words: usize,
    max_effects: usize,
) -> Result<MachineRunOutput, ElfError> {
    match run_verified_binary(
        words,
        state_words,
        ElfMode::Machine {
            cmd,
            args,
            out_words,
            max_effects,
        },
    )? {
        VerifiedRunOutput::Machine(out) => Ok(out),
        VerifiedRunOutput::Pure(_) => unreachable!("Machine mode always yields Machine output"),
    }
}

#[cfg(test)]
mod tests {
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
}
