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

/// Extended v3+ flat-memory ABI constants matching `WrelaCore.Constitution.SpecBridge.extendedFrame`
/// and `WrelaCore.Constitution.ExtendedSpec` (`EXT_RAM_END = 0x4003_0000`, 192 KiB covering
/// `V3_ENTROPY_BASE = 0x4001_4000` and `V3_BYTES_OUT_BASE = 0x4001_8000`).
pub const V3_RAM_SIZE: u64 = 0x0003_0000;
pub const V3_RAM_END: u64 = 0x4003_0000;
pub const V3_ENTROPY_BASE: u64 = 0x4001_4000;
pub const V3_BYTES_OUT_BASE: u64 = 0x4001_8000;
pub const V3_INIT_SP: u64 = 0x4002_fff0;
pub const MAX_V3_ENTROPY_WORDS: usize = 2048;

pub const CODE_BASE: u64 = 0x8000_0000;
/// Size of the candidate RX code page `[CODE_BASE, HALT_ADDR)` (`PF_R | PF_X`).
pub const CODE_PAGE_SIZE: u64 = 0x0000_1000;
/// Fixed guest return address (`ra = HALT_ADDR`) placed in a dedicated `PF_X`-only
/// execute-only page (`[0x8000_1000, 0x8000_2000)`), containing ONLY a 4-word jump
/// trampoline to the CSPRNG-randomized `PF_X`-only epilogue page and a 2-word launch
/// pad at `LAUNCH_PAD_ADDR`, with `UNIMP_GUARD_WORD` (`0x0000_0000`) filling the rest
/// and ZERO `ecall` instructions anywhere in `[0x8000_0000, 0x8000_2000)`.
pub const HALT_ADDR: u64 = 0x8000_1000;
pub const HALT_PAGE_SIZE: u64 = 0x0000_1000;
/// Combined fixed address span `[CODE_BASE, CODE_BASE + CODE_SEG_SIZE)` covering candidate
/// code plus the `PF_X`-only `HALT_ADDR` trampoline page.
pub const CODE_SEG_SIZE: u64 = 0x0000_2000;
/// Size of the CSPRNG-randomized `PF_X`-only bootstrap/epilogue stub page.
pub const STUB_PAGE_SIZE: u64 = 0x0000_1000;
/// Offset of `_start` (bootstrap entry) inside the CSPRNG-randomized `PF_X`-only stub page.
pub const STUB_START_OFF: u64 = 0x0000_0200;
/// Minimum virtual address of the CSPRNG-randomized `PF_X`-only stub page (`>= 255 MiB`
/// above `RAM_END` and `>= 16 MiB` below `CODE_BASE`, separated on both sides by thousands
/// of unmapped guard pages while keeping the total ELF address span within 1 GiB for QEMU).
pub const STUB_VADDR_MIN: u64 = 0x5000_0000;
/// Exclusive upper bound of the CSPRNG-randomized `PF_X`-only stub page (`192,512` pages).
pub const STUB_VADDR_MAX_EXCL: u64 = 0x7f00_0000;
/// 2-word `PF_X`-only launch pad at the tail of the `HALT_ADDR` page (`t0 = 0; jal x0, CODE_BASE`)
/// so bootstrap enters `CODE_BASE` with every non-ABI register strictly zero.
const LAUNCH_PAD_ADDR: u64 = 0x8000_1ff8;

/// Explicit 32-bit illegal instruction guard word (`unimp`) placed after candidate code words.
pub const UNIMP_GUARD_WORD: u32 = 0x0000_0000;

/// Number of framing nonce bytes prepended and appended to guest stdout by the `PF_X`-only epilogue.
const FRAME_NONCE_BYTES: usize = 8;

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
pub const INIT_OUT_BYTES_OFF: i32 = -0x7b0;
pub const INIT_EFF_BYTES_OFF: i32 = -0x7a8;
// Halt epilogue saves final (a0, a1, a2) and per-run framing nonces into writable RAM at
// IN_BASE (0x40000000..0x40000028), which is unused after the candidate reaches HALT_ADDR
// and disjoint from OUT_BASE (0x40004000) and EFFECT_BASE (0x40006000).
const RET_SAVE_A0_OFF: i32 = 0x0;
const RET_SAVE_A1_OFF: i32 = 0x8;
const RET_SAVE_A2_OFF: i32 = 0x10;
const RET_SAVE_PREFIX_OFF: i32 = 0x18;
const RET_SAVE_SUFFIX_OFF: i32 = 0x20;

const DEFAULT_QEMU_TIMEOUT: Duration = Duration::from_secs(10);
pub const MAX_QEMU_OUTPUT_BYTES: u64 = 64 * 1024;

/// Canonical QEMU RISC-V CPU profile for RVV 1.0 + Zkr programs (Zfa disabled; scalar/vector
/// FP instructions are statically rejected by `is_forbidden_fp_word`).
pub const QEMU_RISCV64_CPU_FLAGS: &str = "rv64,c=false,zfa=false,zbb=true,v=true,vlen=128,zkr=true";

/// Deterministic QEMU RISC-V CPU profile for RVV 1.0 programs with Zkr `seed` strictly disabled.
pub const QEMU_RISCV64_CPU_FLAGS_NO_ZKR: &str =
    "rv64,c=false,zfa=false,zbb=true,v=true,vlen=128,zkr=false";

/// Hardened scalar QEMU RISC-V CPU profile with unmodeled `F`, `D`, `Zfa`, and `C` physically
/// disabled and Zkr `seed` enabled (for entropy-declared non-RVV specs).
pub const QEMU_RISCV64_CPU_FLAGS_SCALAR_ZKR: &str =
    "rv64,c=false,f=false,d=false,zfa=false,zbb=true,zkr=true";

/// Hardened deterministic scalar QEMU RISC-V CPU profile with unmodeled `F`, `D`, `Zfa`, `C`,
/// AND `Zkr` all physically disabled (default for deterministic v2/Stage-2 binaries).
pub const QEMU_RISCV64_CPU_FLAGS_SCALAR_NO_ZKR: &str =
    "rv64,c=false,f=false,d=false,zfa=false,zbb=true,zkr=false";

/// Returns `true` iff `word` is NOT a standard 32-bit RV64 instruction encoding
/// (`(word & 0x3) != 0x3`), catching 16-bit compressed RVC instructions that could
/// advance PC by 2 bytes to smuggle misaligned `ecall`/CSR instructions.
pub const fn is_compressed_rvc_word(word: u32) -> bool {
    (word & 0x3) != 0x3
}

/// Returns `true` iff `word` is the exact Zkr entropy CSR instruction
/// `csrrw rd, seed(0x015), x0` (`opcode=0x73, funct3=1, rs1=x0, csr=0x015`),
/// matching `WrelaCore.Isa.Rv64.decodeExt`.
pub const fn is_zkr_seed_word(word: u32) -> bool {
    (word & 0xffff_f07f) == 0x0150_1073
}

/// Returns `true` iff `word` uses a forbidden RV64 SYSTEM opcode `0x73`
/// (`ecall`, `ebreak`, or any non-Zkr CSR instruction).
pub const fn is_forbidden_system_word(word: u32) -> bool {
    (word & 0x7f) == 0x73 && !is_zkr_seed_word(word)
}

/// Returns `true` iff `word` is one of the exact 10 formally modeled integer RVV 1.0
/// instructions in `WrelaCore.Isa.Rv64`:
/// 1. `vsetvli` (`opcode=0x57, funct3=7, bit31=0`)
/// 2. unmasked unit-stride `vle64.v` (`opcode=0x07, funct3=7, lumop=0, vm=1, funct6=0`)
/// 3. unmasked unit-stride `vse64.v` (`opcode=0x27, funct3=7, sumop=0, vm=1, funct6=0`)
/// 4. `vadd.vv` (`opcode=0x57, funct3=0, funct6=0x00`)
/// 5. `vsub.vv` (`opcode=0x57, funct3=0, funct6=0x02`)
/// 6. `vmul.vv` (`opcode=0x57, funct3=2, funct6=0x25`)
/// 7. `vredsum.vs` (`opcode=0x57, funct3=2, funct6=0x00`)
/// 8. `vmv.x.s` (`opcode=0x57, funct3=2, funct6=0x10, vm=1, vs1=0`)
/// 9. `vmv.v.x` (`opcode=0x57, funct3=4, funct6=0x17, vm=1, vs2=0`)
/// 10. `vmv.v.i` (`opcode=0x57, funct3=3, funct6=0x17, vm=1, vs2=0`)
pub const fn is_rvv_word(word: u32) -> bool {
    let opcode = word & 0x7f;
    let funct3 = (word >> 12) & 0x7;
    let vs1 = (word >> 15) & 0x1f;
    let vs2 = (word >> 20) & 0x1f;
    let vm = (word >> 25) & 1;
    let funct6 = word >> 26;
    if opcode == 0x57 {
        match funct3 {
            0x7 => (word >> 31) == 0,
            0x0 => funct6 == 0x00 || funct6 == 0x02,
            0x2 => funct6 == 0x25 || funct6 == 0x00 || (funct6 == 0x10 && vm == 1 && vs1 == 0),
            0x4 => funct6 == 0x17 && vm == 1 && vs2 == 0,
            0x3 => funct6 == 0x17 && vm == 1 && vs2 == 0,
            _ => false,
        }
    } else if opcode == 0x07 || opcode == 0x27 {
        funct3 == 0x7 && vs2 == 0 && vm == 1 && funct6 == 0
    } else {
        false
    }
}

/// Returns `true` iff `word` is a disallowed RV64 `JALR` (`opcode == 0x67`) encoding:
/// non-zero `funct3`, non-zero signed 12-bit offset (`imm != 0`), non-zero `rd` (`rd != x0`),
/// or non-return link register (`rs1` outside `{x1 (ra), x3 (subroutine link)}`).
/// Statically blocks `JALR x0, x1, +offset` (`HALT_ADDR + offset`), `LUI+ADDI+JALR x0, t0, 0`,
/// and JOP gadgets (`exploit_jop_uname.bin`) before QEMU even launches.
pub const fn is_forbidden_jalr_word(word: u32) -> bool {
    if (word & 0x7f) != 0x67 {
        return false;
    }
    let rd = (word >> 7) & 0x1f;
    let funct3 = (word >> 12) & 0x7;
    let rs1 = (word >> 15) & 0x1f;
    let imm12 = word >> 20;
    funct3 != 0 || imm12 != 0 || rd != 0 || (rs1 != 1 && rs1 != 3)
}

/// Returns `true` iff `word` uses an unmodeled RISC-V floating-point extension (`F`, `D`, `Q`,
/// `Zfh`, `Zfa`, or RVV vector-FP `OPFVV`/`OPFVF`).
pub const fn is_forbidden_fp_word(word: u32) -> bool {
    let opcode = word & 0x7f;
    let funct3 = (word >> 12) & 0x7;
    match opcode {
        0x43 | 0x47 | 0x4b | 0x4f | 0x53 => true,
        0x07 | 0x27 => !(funct3 == 0x7 && ((word >> 20) & 0x1f) == 0 && (word >> 26) == 0),
        0x57 => funct3 == 0x1 || funct3 == 0x5,
        _ => false,
    }
}

/// Selects the tightest QEMU `-cpu` profile required by `words` and `allow_zkr`:
/// non-RVV programs physically disable `F`/`D` (`f=false,d=false,zfa=false`); deterministic
/// programs (`allow_zkr == false`) always disable `Zkr` (`zkr=false`).
pub fn select_qemu_cpu_flags(words: &[u32], allow_zkr: bool) -> &'static str {
    let uses_rvv = words.iter().any(|&w| is_rvv_word(w));
    match (uses_rvv, allow_zkr) {
        (false, false) => QEMU_RISCV64_CPU_FLAGS_SCALAR_NO_ZKR,
        (false, true) => QEMU_RISCV64_CPU_FLAGS_SCALAR_ZKR,
        (true, false) => QEMU_RISCV64_CPU_FLAGS_NO_ZKR,
        (true, true) => QEMU_RISCV64_CPU_FLAGS,
    }
}

/// Validates that no static `JAL` (`0x6f`) or conditional branch (`0x63`) instruction in
/// `words` targets the halt trampoline / `STUB_ECALL` (`>= HALT_ADDR + 4`) or bootstrap stub.
fn validate_static_branch_targets(words: &[u32]) -> Result<(), ElfError> {
    for (idx, &w) in words.iter().enumerate() {
        let opcode = w & 0x7f;
        let pc = CODE_BASE + (idx as u64) * 4;
        if opcode == 0x6f {
            let b20 = (w >> 31) & 1;
            let b10_1 = (w >> 21) & 0x3ff;
            let b11 = (w >> 20) & 1;
            let b19_12 = (w >> 12) & 0xff;
            let imm_u = (b20 << 20) | (b19_12 << 12) | (b11 << 11) | (b10_1 << 1);
            let sext21 = (((imm_u as i32) << 11) >> 11) as i64;
            let target = pc.wrapping_add_signed(sext21);
            if (HALT_ADDR + 4..CODE_BASE + CODE_SEG_SIZE).contains(&target) {
                return Err(ElfError::InvalidBinary {
                    message: format!(
                        "candidate word {idx} (JAL 0x{w:08x}) statically targets protected trampoline/STUB_ECALL address 0x{target:08x}"
                    ),
                });
            }
        } else if opcode == 0x63 {
            let b12 = (w >> 31) & 1;
            let b11 = (w >> 7) & 1;
            let b10_5 = (w >> 25) & 0x3f;
            let b4_1 = (w >> 8) & 0x0f;
            let imm_u = (b12 << 12) | (b11 << 11) | (b10_5 << 5) | (b4_1 << 1);
            let sext13 = (((imm_u as i32) << 19) >> 19) as i64;
            let target = pc.wrapping_add_signed(sext13);
            if (HALT_ADDR + 4..CODE_BASE + CODE_SEG_SIZE).contains(&target) {
                return Err(ElfError::InvalidBinary {
                    message: format!(
                        "candidate word {idx} (branch 0x{w:08x}) statically targets protected trampoline/STUB_ECALL address 0x{target:08x}"
                    ),
                });
            }
        }
    }
    Ok(())
}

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

/// Decoded output returned by executing a verified Stage-2 compiler (`CompilerSound`) on
/// `qemu-riscv64`. `CompilerSound` constrains `x10` (status: `0` = ok) and `x11` (output wire
/// word count in `OUT_BASE`), NOT caller-saved `x12`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CompilerRunOutput {
    pub status: u64,
    pub out_len: u64,
    pub out_words: Vec<u64>,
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

fn validate_candidate_word(idx: usize, word: u32, allow_zkr: bool) -> Result<(), ElfError> {
    if is_compressed_rvc_word(word) {
        return Err(ElfError::InvalidBinary {
            message: format!(
                "program word {idx} (0x{word:08x}) has non-32-bit encoding (bits [1:0] != 0b11; 16-bit RVC compressed instructions are forbidden)"
            ),
        });
    }
    if is_forbidden_system_word(word) {
        return Err(ElfError::InvalidBinary {
            message: format!(
                "program word {idx} (0x{word:08x}) uses forbidden RV64 SYSTEM opcode 0x73 (ecall/ebreak/CSR)"
            ),
        });
    }
    if !allow_zkr && is_zkr_seed_word(word) {
        return Err(ElfError::InvalidBinary {
            message: format!(
                "program word {idx} (0x{word:08x}) uses Zkr `seed` instruction which is forbidden on deterministic specifications (requires explicit entropy/Zkr allowance)"
            ),
        });
    }
    if is_forbidden_fp_word(word) {
        return Err(ElfError::InvalidBinary {
            message: format!(
                "program word {idx} (0x{word:08x}) uses unmodeled RISC-V floating-point extension (F/D/Zfa/vector-FP are forbidden)"
            ),
        });
    }
    if is_forbidden_jalr_word(word) {
        return Err(ElfError::InvalidBinary {
            message: format!(
                "program word {idx} (0x{word:08x}) uses forbidden JALR encoding (only zero-offset return forms `jalr x0, x1/x3, 0` are permitted)"
            ),
        });
    }
    Ok(())
}

/// Parses raw little-endian 32-bit RV64 instruction words from bytes at a boundary,
/// rejecting Zkr `seed` instructions unless `allow_zkr` is explicitly `true` (defense-in-depth
/// against Zkr Trojan bypasses on deterministic specs, `K1.bin`, and `C.bin`).
pub fn decode_program_bytes_with_zkr(bytes: &[u8], allow_zkr: bool) -> Result<Vec<u32>, ElfError> {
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
        validate_candidate_word(idx, word, allow_zkr)?;
        words.push(word);
    }
    Ok(words)
}

/// Parses raw little-endian 32-bit RV64IM+Zbb+RVV+A instruction words for deterministic
/// specifications (rejecting Zkr `seed` unless explicitly permitted via
/// `decode_program_bytes_with_zkr(bytes, true)`).
pub fn decode_program_bytes(bytes: &[u8]) -> Result<Vec<u32>, ElfError> {
    decode_program_bytes_with_zkr(bytes, false)
}

/// Reads and validates a raw RV64 binary file (`prog.bin`), optionally permitting Zkr `seed`.
pub fn read_program_file_with_zkr(
    path: &Path,
    allow_zkr: bool,
) -> Result<(Vec<u8>, Vec<u32>), ElfError> {
    let bytes = fs::read(path).map_err(|e| ElfError::Io {
        path: Some(path.to_path_buf()),
        message: e.to_string(),
    })?;
    let words = decode_program_bytes_with_zkr(&bytes, allow_zkr)?;
    Ok((bytes, words))
}

/// Reads and validates a deterministic raw RV64IM binary file (`prog.bin`, Zkr `seed` rejected).
pub fn read_program_file(path: &Path) -> Result<(Vec<u8>, Vec<u32>), ElfError> {
    read_program_file_with_zkr(path, false)
}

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

pub const fn stub_addi(rd: u32, rs1: u32, imm12: i32) -> u32 {
    (((imm12 as u32) & 0x0fff) << 20) | ((rs1 & 0x1f) << 15) | ((rd & 0x1f) << 7) | 0x13
}

pub const fn stub_ld(rd: u32, rs1: u32, imm12: i32) -> u32 {
    (((imm12 as u32) & 0x0fff) << 20)
        | ((rs1 & 0x1f) << 15)
        | (0x3 << 12)
        | ((rd & 0x1f) << 7)
        | 0x03
}

pub const fn stub_sd(rs1: u32, rs2: u32, imm12: i32) -> u32 {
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

const fn stub_jalr(rd: u32, rs1: u32, imm12: i32) -> u32 {
    (((imm12 as u32) & 0x0fff) << 20) | ((rs1 & 0x1f) << 15) | ((rd & 0x1f) << 7) | 0x67
}

const fn stub_slli(rd: u32, rs1: u32, shamt: u32) -> u32 {
    ((shamt & 0x3f) << 20) | ((rs1 & 0x1f) << 15) | (0x1 << 12) | ((rd & 0x1f) << 7) | 0x13
}

/// Emits 11 sign-extension-free RV64I instructions materializing an arbitrary 64-bit immediate
/// `val` into register `rd` inside the `PF_X`-only epilogue stub (so per-run framing nonces
/// never reside in any guest-readable `PF_R`/`PF_RW` page).
fn push_load_imm64(out: &mut Vec<u32>, rd: u32, val: u64) {
    out.push(stub_addi(rd, 0, ((val >> 55) & 0x1ff) as i32));
    for shift in [44u32, 33, 22, 11, 0] {
        out.push(stub_slli(rd, rd, 11));
        out.push(stub_addi(rd, rd, ((val >> shift) & 0x7ff) as i32));
    }
}

fn read_csprng_bytes<const N: usize>() -> Result<[u8; N], ElfError> {
    let mut f = fs::File::open("/dev/urandom").map_err(|e| ElfError::Io {
        path: Some(PathBuf::from("/dev/urandom")),
        message: format!("failed to open /dev/urandom for ELF randomization: {e}"),
    })?;
    let mut buf = [0u8; N];
    f.read_exact(&mut buf).map_err(|e| ElfError::Io {
        path: Some(PathBuf::from("/dev/urandom")),
        message: format!("failed to read CSPRNG bytes from /dev/urandom: {e}"),
    })?;
    Ok(buf)
}

/// Samples CSPRNG per-run `(stub_vaddr, prefix_nonce, suffix_nonce)` from `/dev/urandom`.
fn sample_per_run_elf_secrets() -> Result<(u64, u64, u64), ElfError> {
    let rnd = read_csprng_bytes::<24>()?;
    let raw_page = u64::from_le_bytes(rnd[0..8].try_into().unwrap());
    let min_page = STUB_VADDR_MIN >> 12;
    let max_page = STUB_VADDR_MAX_EXCL >> 12;
    let span_pages = max_page - min_page;
    let page_idx = min_page + (raw_page % span_pages);
    let stub_vaddr = page_idx << 12;

    let mut prefix = u64::from_le_bytes(rnd[8..16].try_into().unwrap());
    if prefix == 0 {
        prefix = 0x9e37_79b9_7f4a_7c15;
    }
    let mut suffix = u64::from_le_bytes(rnd[16..24].try_into().unwrap());
    if suffix == 0 || suffix == prefix {
        suffix ^= 0xd1b5_4a32_d192_ed03;
    }
    Ok((stub_vaddr, prefix, suffix))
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

type FramedElfOutput = (Vec<u8>, [u8; FRAME_NONCE_BYTES], [u8; FRAME_NONCE_BYTES]);

/// Builds a minimal static RV64 ELF64 executable matching the exact Wrela v2 flat-memory ABI
/// with explicit Zkr `seed` control, `unimp` fallthrough guard words before `HALT_ADDR`,
/// static jump/branch/JALR checks, a dedicated `PF_X`-only `HALT_ADDR` trampoline page, a
/// CSPRNG-randomized `PF_X`-only bootstrap/epilogue segment separated by unmapped guard pages,
/// and per-run CSPRNG 64-bit stdout framing nonces.
fn build_static_elf64_framed(
    words: &[u32],
    input_words: &[u64],
    mode: ElfMode,
    allow_zkr: bool,
) -> Result<FramedElfOutput, ElfError> {
    build_static_elf64_framed_with_v3_ram(words, input_words, mode, allow_zkr, None)
}

fn build_static_elf64_framed_with_v3_ram(
    words: &[u32],
    input_words: &[u64],
    mode: ElfMode,
    allow_zkr: bool,
    v3_entropy_words: Option<&[u64]>,
) -> Result<FramedElfOutput, ElfError> {
    if words.is_empty() || words.len() > MAX_PROGRAM_WORDS {
        return Err(ElfError::InvalidBinary {
            message: format!(
                "candidate word count {} outside valid ABI range 1..={MAX_PROGRAM_WORDS}",
                words.len()
            ),
        });
    }
    for (idx, &word) in words.iter().enumerate() {
        validate_candidate_word(idx, word, allow_zkr)?;
    }
    validate_static_branch_targets(words)?;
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

    if let Some(ent) = v3_entropy_words
        && ent.len() > MAX_V3_ENTROPY_WORDS
    {
        return Err(ElfError::InvalidInput {
            message: format!(
                "v3 entropy word count {} exceeds MAX_V3_ENTROPY_WORDS ({MAX_V3_ENTROPY_WORDS})",
                ent.len()
            ),
        });
    }
    const {
        assert!(RAM_BASE - ELF_HDR_VADDR == ELF_HDR_SIZE);
        assert!(RAM_END - RAM_BASE == RAM_SIZE);
        assert!(V3_RAM_END - RAM_BASE == V3_RAM_SIZE);
        assert!(V3_ENTROPY_BASE >= RAM_BASE && V3_ENTROPY_BASE + (MAX_V3_ENTROPY_WORDS as u64) * 8 <= V3_BYTES_OUT_BASE);
        assert!(V3_INIT_SP >= V3_BYTES_OUT_BASE && V3_INIT_SP < V3_RAM_END);
        assert!(OUT_BASE < EFFECT_BASE && EFFECT_BASE < SCRATCH_BASE);
        assert!(EFFECT_BASE + (MAX_EFFECTS as u64) * 32 <= SCRATCH_BASE);
        assert!(INIT_SP >= SCRATCH_BASE && INIT_SP < RAM_END);
        assert!(CODE_BASE + CODE_PAGE_SIZE == HALT_ADDR);
        assert!(CODE_BASE + (MAX_PROGRAM_WORDS as u64) * 4 + 4 <= HALT_ADDR);
        assert!(HALT_ADDR + HALT_PAGE_SIZE == CODE_BASE + CODE_SEG_SIZE);
        assert!(LAUNCH_PAD_ADDR >= HALT_ADDR + 0x100 && LAUNCH_PAD_ADDR + 8 == HALT_ADDR + HALT_PAGE_SIZE);
        assert!(STUB_VADDR_MIN >= V3_RAM_END + 0x0f00_0000);
        assert!(STUB_VADDR_MAX_EXCL + 0x0100_0000 <= CODE_BASE);
        assert!(STUB_START_OFF < STUB_PAGE_SIZE);
    }

    let (stub_vaddr, prefix_nonce, suffix_nonce) = sample_per_run_elf_secrets()?;
    let start_vaddr = stub_vaddr + STUB_START_OFF;

    let use_v3_ram = v3_entropy_words.is_some();
    let active_ram_size = if use_v3_ram { V3_RAM_SIZE } else { RAM_SIZE };
    let active_init_sp = if use_v3_ram { V3_INIT_SP } else { INIT_SP };

    let hdr_len = ELF_HDR_SIZE as usize;
    let ram_len = active_ram_size as usize;
    let code_file_off = hdr_len + ram_len;
    let halt_file_off = code_file_off + (CODE_PAGE_SIZE as usize);
    let stub_file_off = halt_file_off + (HALT_PAGE_SIZE as usize);
    let total_len = stub_file_off + (STUB_PAGE_SIZE as usize);
    let mut image = vec![0u8; total_len];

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
    put_u64(&mut image, 24, start_vaddr); // e_entry in CSPRNG PF_X-only stub page
    put_u64(&mut image, 32, 64); // e_phoff = 64
    put_u64(&mut image, 40, 0); // e_shoff = 0
    put_u32(&mut image, 48, 0); // e_flags = 0
    put_u16(&mut image, 52, 64); // e_ehsize = 64
    put_u16(&mut image, 54, 56); // e_phentsize = 56
    put_u16(&mut image, 56, 5); // e_phnum = 5
    put_u16(&mut image, 58, 0); // e_shentsize = 0
    put_u16(&mut image, 60, 0); // e_shnum = 0
    put_u16(&mut image, 62, 0); // e_shstrndx = 0

    // Program header 0: PT_LOAD R  [0x3ffff000, 0x40000000) at file offset 0x0000 (PF_R ONLY)
    write_phdr(&mut image, 64, 4, 0, ELF_HDR_VADDR, ELF_HDR_SIZE);
    // Program header 1: PT_LOAD RW [RAM_BASE, RAM_BASE + active_ram_size) at file offset 0x1000 (PF_R | PF_W)
    write_phdr(&mut image, 64 + 56, 6, ELF_HDR_SIZE, RAM_BASE, active_ram_size);
    // Program header 2: PT_LOAD RX [0x80000000, 0x80001000) at file offset 0x11000 (PF_R | PF_X, candidate only!)
    write_phdr(
        &mut image,
        64 + 112,
        5,
        code_file_off as u64,
        CODE_BASE,
        CODE_PAGE_SIZE,
    );
    // Program header 3: PT_LOAD X  [0x80001000, 0x80002000) at file offset 0x12000 (PF_X ONLY, HALT trampoline!)
    write_phdr(
        &mut image,
        64 + 168,
        1,
        halt_file_off as u64,
        HALT_ADDR,
        HALT_PAGE_SIZE,
    );
    // Program header 4: PT_LOAD X  [stub_vaddr, stub_vaddr+0x1000) at file offset 0x13000 (PF_X ONLY, CSPRNG epilogue + bootstrap!)
    write_phdr(
        &mut image,
        64 + 224,
        1,
        stub_file_off as u64,
        stub_vaddr,
        STUB_PAGE_SIZE,
    );

    // -----------------------------------------------------------------------
    // Initial ABI register table at 0x3ffff800 (file offset 0x0800, read-only)
    // (Contains ZERO nonces and ZERO stub_vaddr pointers!)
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
            if use_v3_ram { V3_ENTROPY_BASE } else { 0u64 },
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
        HALT_ADDR,      // x1 (ra)
        active_init_sp, // x2 (sp)
        IN_BASE,        // x10 (a0)
        a1,             // x11 (a1)
        a2,             // x12 (a2)
        a3,             // x13 (a3)
        a4,             // x14 (a4)
        a5,             // x15 (a5)
        a6,             // x16 (a6 = OUT_BASE)
        a7,             // x17 (a7 = 0 for v2 Pure, V3_ENTROPY_BASE for v3 Pure, EFFECT_BASE for Machine)
        out_bytes,      // OUT_BASE byte count for halt dump
        eff_bytes,      // EFFECT_BASE byte count for machine halt dump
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

    // Optional v3+ entropy tape words at V3_ENTROPY_BASE = 0x40014000
    if let Some(ent) = v3_entropy_words {
        let ent_file_off = hdr_len + ((V3_ENTROPY_BASE - RAM_BASE) as usize);
        for (idx, &val) in ent.iter().enumerate() {
            put_u64(&mut image, ent_file_off + idx * 8, val);
        }
    }

    // -----------------------------------------------------------------------
    // Segment 2 (`PF_R | PF_X`): Candidate raw RV64 words verbatim at CODE_BASE,
    // followed strictly by `UNIMP_GUARD_WORD` (`0x0000_0000`) trap words to HALT_ADDR.
    // -----------------------------------------------------------------------
    for (idx, &w) in words.iter().enumerate() {
        put_u32(&mut image, code_file_off + idx * 4, w);
    }
    let guard_end_words = (CODE_PAGE_SIZE / 4) as usize;
    for idx in words.len()..guard_end_words {
        put_u32(&mut image, code_file_off + idx * 4, UNIMP_GUARD_WORD);
    }

    // -----------------------------------------------------------------------
    // Segment 3 (`PF_X`-only): Halt trampoline at HALT_ADDR = 0x80001000 (4 words),
    // `UNIMP_GUARD_WORD` trap fill across `[0x80001010, 0x80001ff8)`, and 2-word
    // zero-register launch pad at `LAUNCH_PAD_ADDR = 0x80001ff8`. ZERO `ecall` here!
    // -----------------------------------------------------------------------
    let page_idx = stub_vaddr >> 12;
    let mut lo12 = (page_idx & 0xfff) as i32;
    if lo12 >= 0x800 {
        lo12 -= 0x1000;
    }
    let hi20 = ((page_idx as i64 - lo12 as i64) >> 12) as u32;
    let halt_trampoline: [u32; 4] = [
        stub_lui(5, hi20),        // t0 = hi20 << 12 (positive, bit 31 = 0)
        stub_addi(5, 5, lo12),    // t0 = page_idx
        stub_slli(5, 5, 12),      // t0 = stub_vaddr (epilogue)
        stub_jalr(0, 5, 0),       // jump to randomized PF_X-only epilogue
    ];
    for (idx, &w) in halt_trampoline.iter().enumerate() {
        put_u32(&mut image, halt_file_off + idx * 4, w);
    }
    let launch_off = (LAUNCH_PAD_ADDR - HALT_ADDR) as usize;
    let jump_to_code = (CODE_BASE as i64 - (LAUNCH_PAD_ADDR + 4) as i64) as i32;
    put_u32(&mut image, halt_file_off + launch_off, stub_addi(5, 0, 0)); // clear t0 -> 0
    put_u32(&mut image, halt_file_off + launch_off + 4, stub_jal(0, jump_to_code)); // jump to CODE_BASE

    // -----------------------------------------------------------------------
    // Segment 4 (`PF_X`-only at CSPRNG `stub_vaddr`):
    // - Offset 0x000: Framed stdout result epilogue + `SYS_exit(0)`
    // - Offset 0x200: `_start` bootstrap clearing all non-ABI GPRs and entering `LAUNCH_PAD_ADDR`
    // -----------------------------------------------------------------------
    let mut epilogue_stub = Vec::with_capacity(64);
    // t0 (x5) = 0x40000000 (RAM_BASE); save a0, a1, a2 and materialize per-run framing nonces
    // strictly inside this execute-only page!
    epilogue_stub.push(stub_lui(5, (RAM_BASE >> 12) as u32));
    epilogue_stub.push(stub_sd(5, 10, RET_SAVE_A0_OFF));
    epilogue_stub.push(stub_sd(5, 11, RET_SAVE_A1_OFF));
    epilogue_stub.push(stub_sd(5, 12, RET_SAVE_A2_OFF));
    push_load_imm64(&mut epilogue_stub, 6, prefix_nonce);
    epilogue_stub.push(stub_sd(5, 6, RET_SAVE_PREFIX_OFF));
    push_load_imm64(&mut epilogue_stub, 7, suffix_nonce);
    epilogue_stub.push(stub_sd(5, 7, RET_SAVE_SUFFIX_OFF));

    // SYS_write(fd=1, buf=RAM_BASE+0x18, len=8) -> [prefix_nonce]
    epilogue_stub.push(stub_addi(10, 0, 1));
    epilogue_stub.push(stub_addi(11, 5, RET_SAVE_PREFIX_OFF));
    epilogue_stub.push(stub_addi(12, 0, FRAME_NONCE_BYTES as i32));
    epilogue_stub.push(stub_addi(17, 0, 64));
    epilogue_stub.push(STUB_ECALL);

    match mode {
        ElfMode::Pure {
            out_words,
            out_is_array,
            ..
        } => {
            // SYS_write(fd=1, buf=0x40000000, len=8) -> [a0]
            epilogue_stub.push(stub_lui(5, (RAM_BASE >> 12) as u32));
            epilogue_stub.push(stub_addi(10, 0, 1));
            epilogue_stub.push(stub_addi(11, 5, RET_SAVE_A0_OFF));
            epilogue_stub.push(stub_addi(12, 0, 8));
            epilogue_stub.push(stub_addi(17, 0, 64));
            epilogue_stub.push(STUB_ECALL);

            if out_is_array && out_words > 0 {
                // Reload t0 = 0x40000000 defensively, then SYS_write(1, OUT_BASE, out_bytes)
                epilogue_stub.push(stub_lui(5, (RAM_BASE >> 12) as u32));
                epilogue_stub.push(stub_addi(10, 0, 1));
                epilogue_stub.push(stub_lui(11, (OUT_BASE >> 12) as u32));
                epilogue_stub.push(stub_ld(12, 5, INIT_OUT_BYTES_OFF));
                epilogue_stub.push(stub_addi(17, 0, 64));
                epilogue_stub.push(STUB_ECALL);
            }
        }
        ElfMode::Machine {
            out_words,
            max_effects,
            ..
        } => {
            // SYS_write(fd=1, buf=0x40000000, len=24) -> [a0=status, a1=reply, a2=effect_count]
            epilogue_stub.push(stub_lui(5, (RAM_BASE >> 12) as u32));
            epilogue_stub.push(stub_addi(10, 0, 1));
            epilogue_stub.push(stub_addi(11, 5, RET_SAVE_A0_OFF));
            epilogue_stub.push(stub_addi(12, 0, 24));
            epilogue_stub.push(stub_addi(17, 0, 64));
            epilogue_stub.push(STUB_ECALL);

            if out_words > 0 {
                // Reload t0 = 0x40000000 defensively, then SYS_write(1, OUT_BASE, out_bytes)
                epilogue_stub.push(stub_lui(5, (RAM_BASE >> 12) as u32));
                epilogue_stub.push(stub_addi(10, 0, 1));
                epilogue_stub.push(stub_lui(11, (OUT_BASE >> 12) as u32));
                epilogue_stub.push(stub_ld(12, 5, INIT_OUT_BYTES_OFF));
                epilogue_stub.push(stub_addi(17, 0, 64));
                epilogue_stub.push(STUB_ECALL);
            }

            if max_effects > 0 {
                // Reload t0 = 0x40000000 defensively, then SYS_write(1, EFFECT_BASE, eff_bytes)
                epilogue_stub.push(stub_lui(5, (RAM_BASE >> 12) as u32));
                epilogue_stub.push(stub_addi(10, 0, 1));
                epilogue_stub.push(stub_lui(11, (EFFECT_BASE >> 12) as u32));
                epilogue_stub.push(stub_ld(12, 5, INIT_EFF_BYTES_OFF));
                epilogue_stub.push(stub_addi(17, 0, 64));
                epilogue_stub.push(STUB_ECALL);
            }
        }
    }

    // SYS_write(fd=1, buf=RAM_BASE+0x20, len=8) -> [suffix_nonce]
    epilogue_stub.push(stub_lui(5, (RAM_BASE >> 12) as u32));
    epilogue_stub.push(stub_addi(10, 0, 1));
    epilogue_stub.push(stub_addi(11, 5, RET_SAVE_SUFFIX_OFF));
    epilogue_stub.push(stub_addi(12, 0, FRAME_NONCE_BYTES as i32));
    epilogue_stub.push(stub_addi(17, 0, 64));
    epilogue_stub.push(STUB_ECALL);

    // SYS_exit(0)
    epilogue_stub.push(stub_addi(10, 0, 0));
    epilogue_stub.push(stub_addi(17, 0, 93));
    epilogue_stub.push(STUB_ECALL);

    let max_epilogue_words = (STUB_START_OFF / 4) as usize;
    debug_assert!(epilogue_stub.len() <= max_epilogue_words);
    for (idx, &w) in epilogue_stub.iter().enumerate() {
        put_u32(&mut image, stub_file_off + idx * 4, w);
    }

    // Bootstrap stub at `stub_vaddr + STUB_START_OFF`:
    // Clears all non-ABI GPRs, loads ra/sp/a0..a7 from 0x3ffff800, jumps to LAUNCH_PAD_ADDR
    // (`0x8000_1ff8`) which clears t0=0 and jumps directly into CODE_BASE (`0x8000_0000`).
    let mut boot_stub = Vec::with_capacity(48);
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
    // Materialize LAUNCH_PAD_ADDR = 0x0000_0000_8000_1ff8 = ((1 << 19) + 2) << 12 - 8 into t0.
    boot_stub.push(stub_addi(5, 0, 1));
    boot_stub.push(stub_slli(5, 5, 19));
    boot_stub.push(stub_addi(5, 5, 2));
    boot_stub.push(stub_slli(5, 5, 12));
    boot_stub.push(stub_addi(5, 5, -8));
    boot_stub.push(stub_jalr(0, 5, 0));

    let boot_file_off = stub_file_off + (STUB_START_OFF as usize);
    debug_assert!(boot_stub.len() * 4 <= (STUB_PAGE_SIZE - STUB_START_OFF) as usize);
    for (idx, &w) in boot_stub.iter().enumerate() {
        put_u32(&mut image, boot_file_off + idx * 4, w);
    }

    Ok((image, prefix_nonce.to_le_bytes(), suffix_nonce.to_le_bytes()))
}

/// Builds a minimal static RV64 ELF64 executable matching the exact Wrela v2 flat-memory ABI
/// with explicit Zkr `seed` control, `unimp` fallthrough guard words before `HALT_ADDR`,
/// static jump/branch/JALR checks, and randomized `PF_X`-only bootstrap/epilogue isolation.
pub fn build_static_elf64_with_zkr(
    words: &[u32],
    input_words: &[u64],
    mode: ElfMode,
    allow_zkr: bool,
) -> Result<Vec<u8>, ElfError> {
    build_static_elf64_framed(words, input_words, mode, allow_zkr).map(|(img, _, _)| img)
}

/// Builds a minimal deterministic static RV64IM ELF64 executable (Zkr `seed` rejected).
pub fn build_static_elf64(
    words: &[u32],
    input_words: &[u64],
    mode: ElfMode,
) -> Result<Vec<u8>, ElfError> {
    build_static_elf64_with_zkr(words, input_words, mode, false)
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

fn path_under_minimal_sys_dir(path: &Path) -> bool {
    const SYS_DIRS: &[&str] = &["/usr", "/lib", "/lib64", "/bin"];
    SYS_DIRS.iter().any(|d| path.starts_with(d))
}

fn exec_elf_qemu_with_cpu(
    elf_bytes: &[u8],
    cpu_flags: &str,
    timeout: Duration,
) -> Result<Vec<u8>, ElfError> {
    let bwrap_bin = find_exe_on_path("bwrap").ok_or_else(|| ElfError::Io {
        path: None,
        message: "`bwrap` not found on PATH; refusing to execute qemu-riscv64 unsandboxed"
            .to_string(),
    })?;
    let qemu_bin = find_exe_on_path("qemu-riscv64").ok_or_else(|| ElfError::Io {
        path: None,
        message: "`qemu-riscv64` not found on PATH".to_string(),
    })?;
    let prlimit_bin = find_exe_on_path("prlimit");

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

    // Minimal host filesystem view: bind ONLY `/usr`, `/lib`, `/lib64`, `/bin` needed by
    // `qemu-riscv64` (NO `/`, NO `/etc`, NO `/home`, NO `/var`, NO `/run`) plus a 16 MiB
    // size-capped `/tmp` tmpfs.
    let mut bwrap_args: Vec<std::ffi::OsString> = Vec::new();
    for sys_dir in ["/usr", "/lib", "/lib64", "/bin"] {
        let p = Path::new(sys_dir);
        if p.exists() {
            bwrap_args.push("--ro-bind".into());
            bwrap_args.push(sys_dir.into());
            bwrap_args.push(sys_dir.into());
        }
    }
    bwrap_args.extend([
        std::ffi::OsString::from("--size"),
        "16777216".into(),
        "--tmpfs".into(),
        "/tmp".into(),
        "--dev".into(),
        "/dev".into(),
        "--proc".into(),
        "/proc".into(),
        "--clearenv".into(),
    ]);
    if !path_under_minimal_sys_dir(&qemu_bin)
        && let Some(parent) = qemu_bin.parent()
    {
        bwrap_args.push("--ro-bind".into());
        bwrap_args.push(parent.as_os_str().to_os_string());
        bwrap_args.push(parent.as_os_str().to_os_string());
    }
    if let Ok(canon_qemu) = fs::canonicalize(&qemu_bin)
        && canon_qemu != qemu_bin
        && !path_under_minimal_sys_dir(&canon_qemu)
        && let Some(parent) = canon_qemu.parent()
    {
        bwrap_args.push("--ro-bind".into());
        bwrap_args.push(parent.as_os_str().to_os_string());
        bwrap_args.push(parent.as_os_str().to_os_string());
    }
    if let Some(ref prl) = prlimit_bin
        && !path_under_minimal_sys_dir(prl)
        && let Some(parent) = prl.parent()
    {
        bwrap_args.push("--ro-bind".into());
        bwrap_args.push(parent.as_os_str().to_os_string());
        bwrap_args.push(parent.as_os_str().to_os_string());
    }
    bwrap_args.extend([
        std::ffi::OsString::from("--ro-bind"),
        tmp_path.as_os_str().to_os_string(),
        "/tmp/prog.elf".into(),
        "--setenv".into(),
        "PATH".into(),
        "/usr/bin:/bin".into(),
        "--unshare-all".into(),
        "--cap-drop".into(),
        "ALL".into(),
        "--hostname".into(),
        "wrela-sandbox".into(),
        "--new-session".into(),
        "--die-with-parent".into(),
        "--".into(),
    ]);
    // Apply OS resource caps (`RLIMIT_AS`, `RLIMIT_FSIZE`, `RLIMIT_NPROC`) via `prlimit`
    // (or `/bin/sh` `ulimit` fallback) before exec'ing `qemu-riscv64`.
    if let Some(ref prl) = prlimit_bin {
        bwrap_args.extend([
            prl.as_os_str().to_os_string(),
            "--as=8589934592".into(),
            "--fsize=16777216".into(),
            "--nproc=64".into(),
            "--".into(),
            qemu_bin.as_os_str().to_os_string(),
            "-cpu".into(),
            cpu_flags.into(),
            "/tmp/prog.elf".into(),
        ]);
    } else {
        bwrap_args.extend([
            std::ffi::OsString::from("/bin/sh"),
            "-c".into(),
            "ulimit -v 8388608 2>/dev/null || true; ulimit -f 32768 2>/dev/null || true; exec \"$@\""
                .into(),
            "wrela-qemu".into(),
            qemu_bin.as_os_str().to_os_string(),
            "-cpu".into(),
            cpu_flags.into(),
            "/tmp/prog.elf".into(),
        ]);
    }

    let arg_refs: Vec<&std::ffi::OsStr> = bwrap_args.iter().map(|s| s.as_os_str()).collect();
    let result = run_command_with_timeout(bwrap_bin.as_os_str(), &arg_refs, timeout);
    let _ = fs::remove_file(&tmp_path);
    result
}

pub fn run_command_with_timeout(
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
                let _ = child.wait();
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

/// Validates per-run CSPRNG 64-bit stdout prefix & suffix framing nonces emitted by the
/// `PF_X`-only epilogue, returning the unframed payload slice (blocking fake `SYS_write` forgery!).
fn unwrap_framed_stdout<'a>(
    raw_stdout: &'a [u8],
    expected_payload_len: usize,
    prefix_nonce: &[u8; FRAME_NONCE_BYTES],
    suffix_nonce: &[u8; FRAME_NONCE_BYTES],
) -> Result<&'a [u8], ElfError> {
    let expected_total = FRAME_NONCE_BYTES + expected_payload_len + FRAME_NONCE_BYTES;
    if raw_stdout.len() != expected_total {
        return Err(ElfError::BadOutputLength {
            expected: expected_total,
            actual: raw_stdout.len(),
        });
    }
    let got_prefix = &raw_stdout[..FRAME_NONCE_BYTES];
    let got_suffix = &raw_stdout[expected_total - FRAME_NONCE_BYTES..];
    if got_prefix != prefix_nonce || got_suffix != suffix_nonce {
        return Err(ElfError::InvalidBinary {
            message: "QEMU stdout framing nonce mismatch (possible forged SYS_write or hijacked epilogue)"
                .to_string(),
        });
    }
    Ok(&raw_stdout[FRAME_NONCE_BYTES..expected_total - FRAME_NONCE_BYTES])
}

/// Executes verified raw RV64 words inside `bwrap`-sandboxed `qemu-riscv64` with explicit
/// Zkr control (`allow_zkr == false` rejects Zkr `seed` statically AND disables `zkr=false` in QEMU).
pub fn run_verified_binary_with_zkr(
    words: &[u32],
    input_words: &[u64],
    mode: ElfMode,
    allow_zkr: bool,
) -> Result<VerifiedRunOutput, ElfError> {
    let (elf, prefix_nonce, suffix_nonce) =
        build_static_elf64_framed(words, input_words, mode, allow_zkr)?;
    let cpu_flags = select_qemu_cpu_flags(words, allow_zkr);
    let raw_stdout = exec_elf_qemu_with_cpu(&elf, cpu_flags, DEFAULT_QEMU_TIMEOUT)?;

    match mode {
        ElfMode::Pure {
            out_words,
            out_is_array,
            ..
        } => {
            let extra_bytes = if out_is_array { out_words * 8 } else { 0 };
            let expected = 8 + extra_bytes;
            let stdout =
                unwrap_framed_stdout(&raw_stdout, expected, &prefix_nonce, &suffix_nonce)?;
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
            let stdout =
                unwrap_framed_stdout(&raw_stdout, expected, &prefix_nonce, &suffix_nonce)?;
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

/// Executes deterministic verified raw RV64IM words inside `bwrap`-sandboxed `qemu-riscv64`
/// with Zkr `seed` strictly disabled (`allow_zkr = false`).
pub fn run_verified_binary(
    words: &[u32],
    input_words: &[u64],
    mode: ElfMode,
) -> Result<VerifiedRunOutput, ElfError> {
    run_verified_binary_with_zkr(words, input_words, mode, false)
}

/// Executes raw RV64 words in full v2 `Pure` mode on sandboxed `qemu-riscv64` with explicit Zkr control.
pub fn run_pure_qemu_v2_with_zkr(
    words: &[u32],
    input_words: &[u64],
    meta_args: [u64; 5],
    out_words: usize,
    out_is_array: bool,
    allow_zkr: bool,
) -> Result<PureRunOutput, ElfError> {
    match run_verified_binary_with_zkr(
        words,
        input_words,
        ElfMode::Pure {
            meta_args,
            out_words,
            out_is_array,
        },
        allow_zkr,
    )? {
        VerifiedRunOutput::Pure(out) => Ok(out),
        VerifiedRunOutput::Machine(_) => unreachable!("Pure mode always yields Pure output"),
    }
}

/// Executes raw RV64IM words in v3+ extended-RAM `Pure` mode (`V3_RAM_END = 0x4003_0000`,
/// `x17 = V3_ENTROPY_BASE = 0x4001_4000`) on sandboxed `qemu-riscv64` with Zkr `seed` disabled.
/// Matches `WrelaCore.Constitution.ExtendedSpec.initExtPureState` and `SpecBridge.extendedFrame`.
pub fn run_pure_v3_entropy_qemu(
    words: &[u32],
    input_words: &[u64],
    meta_args: [u64; 5],
    entropy_words: &[u64],
    out_words: usize,
    out_is_array: bool,
) -> Result<PureRunOutput, ElfError> {
    let mode = ElfMode::Pure {
        meta_args,
        out_words,
        out_is_array,
    };
    let (elf, prefix_nonce, suffix_nonce) =
        build_static_elf64_framed_with_v3_ram(words, input_words, mode, false, Some(entropy_words))?;
    let cpu_flags = select_qemu_cpu_flags(words, false);
    let raw_stdout = exec_elf_qemu_with_cpu(&elf, cpu_flags, DEFAULT_QEMU_TIMEOUT)?;
    let extra_bytes = if out_is_array { out_words * 8 } else { 0 };
    let expected = 8 + extra_bytes;
    let stdout = unwrap_framed_stdout(&raw_stdout, expected, &prefix_nonce, &suffix_nonce)?;
    let scalar = u64::from_le_bytes(stdout[0..8].try_into().unwrap());
    let mut arr = Vec::with_capacity(if out_is_array { out_words } else { 0 });
    if out_is_array {
        for idx in 0..out_words {
            let base = 8 + idx * 8;
            arr.push(u64::from_le_bytes(stdout[base..base + 8].try_into().unwrap()));
        }
    }
    Ok(PureRunOutput {
        scalar,
        out_words: arr,
    })
}

/// Executes raw RV64IM words in full v2 `Pure` mode on sandboxed `qemu-riscv64` (deterministic, no Zkr).
pub fn run_pure_qemu_v2(
    words: &[u32],
    input_words: &[u64],
    meta_args: [u64; 5],
    out_words: usize,
    out_is_array: bool,
) -> Result<PureRunOutput, ElfError> {
    run_pure_qemu_v2_with_zkr(words, input_words, meta_args, out_words, out_is_array, false)
}

/// Convenience wrapper for single-array scalar `Pure` execution with explicit Zkr control.
pub fn run_pure_qemu_with_zkr(
    words: &[u32],
    xs: &[u64],
    extra_arg: u64,
    allow_zkr: bool,
) -> Result<u64, ElfError> {
    let out = run_pure_qemu_v2_with_zkr(
        words,
        xs,
        [xs.len() as u64, extra_arg, 0, 0, 0],
        1,
        false,
        allow_zkr,
    )?;
    Ok(out.scalar)
}

/// Convenience wrapper for deterministic single-array scalar `Pure` execution (no Zkr).
pub fn run_pure_qemu(words: &[u32], xs: &[u64], extra_arg: u64) -> Result<u64, ElfError> {
    run_pure_qemu_with_zkr(words, xs, extra_arg, false)
}

/// Executes raw RV64 words in `Machine` / `Compose` mode with explicit Zkr control.
pub fn run_machine_qemu_with_zkr(
    words: &[u32],
    state_words: &[u64],
    cmd: u64,
    args: [u64; 3],
    out_words: usize,
    max_effects: usize,
    allow_zkr: bool,
) -> Result<MachineRunOutput, ElfError> {
    match run_verified_binary_with_zkr(
        words,
        state_words,
        ElfMode::Machine {
            cmd,
            args,
            out_words,
            max_effects,
        },
        allow_zkr,
    )? {
        VerifiedRunOutput::Machine(out) => Ok(out),
        VerifiedRunOutput::Pure(_) => unreachable!("Machine mode always yields Machine output"),
    }
}

/// Executes raw RV64IM words in `Machine` / `Compose` mode on sandboxed `qemu-riscv64` (deterministic, no Zkr).
pub fn run_machine_qemu(
    words: &[u32],
    state_words: &[u64],
    cmd: u64,
    args: [u64; 3],
    out_words: usize,
    max_effects: usize,
) -> Result<MachineRunOutput, ElfError> {
    run_machine_qemu_with_zkr(words, state_words, cmd, args, out_words, max_effects, false)
}

/// Executes a formally verified Stage-2 RV64IM compiler (`CompilerSound`) on sandboxed
/// `qemu-riscv64` under `initMachineState compilerWords spec_wire 0 0 0 0` (strictly deterministic,
/// Zkr disabled!), reading `(x10 = status, x11 = out_len, OUT_BASE[0..MAX_OUTPUT_WORDS])` and
/// ignoring caller-saved `x12` (which `CompilerSound` does not constrain).
pub fn run_compiler_qemu(
    words: &[u32],
    spec_wire: &[u64],
) -> Result<CompilerRunOutput, ElfError> {
    let mode = ElfMode::Machine {
        cmd: 0,
        args: [0, 0, 0],
        out_words: MAX_OUTPUT_WORDS,
        max_effects: 0,
    };
    let (elf, prefix_nonce, suffix_nonce) =
        build_static_elf64_framed(words, spec_wire, mode, false)?;
    let cpu_flags = select_qemu_cpu_flags(words, false);
    let raw_stdout = exec_elf_qemu_with_cpu(&elf, cpu_flags, DEFAULT_QEMU_TIMEOUT)?;

    let expected = 24 + MAX_OUTPUT_WORDS * 8;
    let stdout = unwrap_framed_stdout(&raw_stdout, expected, &prefix_nonce, &suffix_nonce)?;
    let status = u64::from_le_bytes(stdout[0..8].try_into().unwrap());
    let out_len = u64::from_le_bytes(stdout[8..16].try_into().unwrap());
    // Intentionally ignore `stdout[16..24]` (caller-saved x12): `CompilerSound` constrains
    // `x10` and `x11` only, so a valid verified compiler may clobber `x12`.
    let mut out_words = Vec::with_capacity(MAX_OUTPUT_WORDS);
    for idx in 0..MAX_OUTPUT_WORDS {
        let base = 24 + idx * 8;
        out_words.push(u64::from_le_bytes(
            stdout[base..base + 8].try_into().unwrap(),
        ));
    }
    Ok(CompilerRunOutput {
        status,
        out_len,
        out_words,
    })
}


