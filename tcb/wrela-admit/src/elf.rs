//! Static RV64IM+Zbb+RVV+A+Zkr ELF64 builder, validator, and hardened `bwrap --seccomp 0`
//! + `qemu-riscv64` execution sandbox (100% pure safe Rust, zero `unsafe`).

use std::ffi::{OsStr, OsString};
use std::fs::{self, File, OpenOptions};
use std::io::{Read, Seek, SeekFrom, Write};
use std::os::unix::fs::OpenOptionsExt;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{Duration, Instant};
use std::{fmt, thread};

pub const MAX_PROGRAM_WORDS: usize = 1020;
pub const STANDARD_16M_MAX_PROGRAM_WORDS: usize = 65_536;
pub const BULK_64M_MAX_PROGRAM_WORDS: usize = 262_144;
pub const STANDARD_16M_RAM_SIZE: u64 = 0x0100_0000;
pub const STANDARD_16M_CODE_PAGE_SIZE: u64 = 0x0004_0000;
pub const STANDARD_16M_CODE_SEG_SIZE: u64 = STANDARD_16M_CODE_PAGE_SIZE + HALT_PAGE_SIZE;
pub const STANDARD_16M_HALT_ADDR: u64 = CODE_BASE + STANDARD_16M_CODE_PAGE_SIZE;
pub const STANDARD_16M_OUT_BASE: u64 = 0x4040_0000;
pub const STANDARD_16M_EFFECT_BASE: u64 = 0x4080_0000;
pub const STANDARD_16M_INIT_SP: u64 = 0x40ff_fff0;
pub const STANDARD_16M_MAX_ARRAY_WORDS: usize = 524_288;
pub const BULK_64M_RAM_SIZE: u64 = 0x0400_0000;
pub const BULK_64M_CODE_PAGE_SIZE: u64 = 0x0010_0000;
pub const BULK_64M_CODE_SEG_SIZE: u64 = BULK_64M_CODE_PAGE_SIZE + HALT_PAGE_SIZE;
pub const BULK_64M_HALT_ADDR: u64 = CODE_BASE + BULK_64M_CODE_PAGE_SIZE;
pub const BULK_64M_OUT_BASE: u64 = 0x4100_0000;
pub const BULK_64M_EFFECT_BASE: u64 = 0x4200_0000;
pub const BULK_64M_INIT_SP: u64 = 0x43ff_fff0;
pub const BULK_64M_MAX_ARRAY_WORDS: usize = 2_097_152;
const BULK_64M_LAUNCH_PAGE_VADDR: u64 = CODE_BASE - HALT_PAGE_SIZE;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Rv64ElfProfile {
    Standard64k,
    Standard16m,
    Bulk64m,
}

impl Rv64ElfProfile {
    pub fn from_target(target: &str) -> Result<Self, ElfError> {
        match target {
            "rv64im" | "rv64im_zbb" | "rv64imv" | "rv64ima_zkr" => Ok(Self::Standard64k),
            "rv64im_standard_16m" => Ok(Self::Standard16m),
            "rv64im_bulk_64m" => Ok(Self::Bulk64m),
            other => Err(ElfError::InvalidBinary {
                message: format!("unsupported RV64 target profile '{other}'"),
            }),
        }
    }

    pub const fn ram_size(self) -> u64 {
        match self {
            Self::Standard64k => RAM_SIZE,
            Self::Standard16m => STANDARD_16M_RAM_SIZE,
            Self::Bulk64m => BULK_64M_RAM_SIZE,
        }
    }

    pub const fn code_page_size(self) -> u64 {
        match self {
            Self::Standard64k => CODE_PAGE_SIZE,
            Self::Standard16m => STANDARD_16M_CODE_PAGE_SIZE,
            Self::Bulk64m => BULK_64M_CODE_PAGE_SIZE,
        }
    }

    pub const fn code_seg_size(self) -> u64 {
        match self {
            Self::Standard64k => CODE_SEG_SIZE,
            Self::Standard16m => STANDARD_16M_CODE_SEG_SIZE,
            Self::Bulk64m => BULK_64M_CODE_SEG_SIZE,
        }
    }

    pub const fn halt_addr(self) -> u64 {
        match self {
            Self::Standard64k => HALT_ADDR,
            Self::Standard16m => STANDARD_16M_HALT_ADDR,
            Self::Bulk64m => BULK_64M_HALT_ADDR,
        }
    }

    pub const fn out_base(self) -> u64 {
        match self {
            Self::Standard64k => OUT_BASE,
            Self::Standard16m => STANDARD_16M_OUT_BASE,
            Self::Bulk64m => BULK_64M_OUT_BASE,
        }
    }

    pub const fn effect_base(self) -> u64 {
        match self {
            Self::Standard64k => EFFECT_BASE,
            Self::Standard16m => STANDARD_16M_EFFECT_BASE,
            Self::Bulk64m => BULK_64M_EFFECT_BASE,
        }
    }

    pub const fn init_sp(self) -> u64 {
        match self {
            Self::Standard64k => INIT_SP,
            Self::Standard16m => STANDARD_16M_INIT_SP,
            Self::Bulk64m => BULK_64M_INIT_SP,
        }
    }

    pub const fn max_program_words(self) -> usize {
        match self {
            Self::Standard64k => MAX_PROGRAM_WORDS,
            Self::Standard16m => STANDARD_16M_MAX_PROGRAM_WORDS,
            Self::Bulk64m => BULK_64M_MAX_PROGRAM_WORDS,
        }
    }

    pub const fn max_input_words(self) -> usize {
        match self {
            Self::Standard64k => MAX_INPUT_WORDS,
            Self::Standard16m => STANDARD_16M_MAX_ARRAY_WORDS,
            Self::Bulk64m => BULK_64M_MAX_ARRAY_WORDS,
        }
    }

    pub const fn max_output_words(self) -> usize {
        self.max_input_words()
    }

    const fn extra_launch_page_vaddr(self) -> Option<u64> {
        match self {
            Self::Bulk64m => Some(BULK_64M_LAUNCH_PAGE_VADDR),
            Self::Standard64k | Self::Standard16m => None,
        }
    }
}

const _: () = {
    let profiles = [
        Rv64ElfProfile::Standard64k,
        Rv64ElfProfile::Standard16m,
        Rv64ElfProfile::Bulk64m,
    ];
    let mut i = 0;
    while i < profiles.len() {
        let p = profiles[i];
        assert!(p.ram_size().is_multiple_of(0x1000));
        assert!(p.code_page_size().is_multiple_of(0x1000));
        assert!(p.code_seg_size() == p.code_page_size() + HALT_PAGE_SIZE);
        assert!(p.halt_addr() == CODE_BASE + p.code_page_size());
        assert!((p.max_program_words() as u64) * 4 <= p.code_page_size());
        assert!(RAM_BASE + p.ram_size() <= STUB_VADDR_MIN);
        assert!(p.out_base() >= RAM_BASE && p.out_base() < RAM_BASE + p.ram_size());
        assert!(p.effect_base() >= p.out_base() && p.effect_base() < RAM_BASE + p.ram_size());
        assert!(p.init_sp() > p.effect_base() && p.init_sp() < RAM_BASE + p.ram_size());
        assert!((p.max_input_words() as u64) * 8 <= p.out_base() - RAM_BASE);
        assert!((p.max_output_words() as u64) * 8 <= p.effect_base() - p.out_base());
        i += 1;
    }
    assert!(STUB_VADDR_MAX_EXCL <= BULK_64M_LAUNCH_PAGE_VADDR);
    assert!(BULK_64M_LAUNCH_PAGE_VADDR + HALT_PAGE_SIZE == CODE_BASE);
};

pub fn max_program_words_for_target(target: &str) -> Result<usize, ElfError> {
    Rv64ElfProfile::from_target(target).map(Rv64ElfProfile::max_program_words)
}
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
pub const EXT_RAM_SIZE: u64 = 0x0003_0000;
pub const EXT_RAM_END: u64 = 0x4003_0000;
pub const EXT_ENTROPY_BASE: u64 = 0x4001_4000;
pub const EXT_BYTES_OUT_BASE: u64 = 0x4001_8000;
pub const PUBLIC_OUT_BASE: u64 = 0x4001_c000;
pub const SECRET_STATE_BASE: u64 = 0x4002_0000;
pub const EXT_SCRATCH_BASE: u64 = 0x4002_4000;
pub const EXT_INIT_SP: u64 = 0x4002_fff0;
pub const MAX_EXT_ENTROPY_WORDS: usize = 2048;
pub const MAX_EXT_BYTES_LEN: usize = 4096;
pub const MAX_PUBLIC_OUT_WORDS: usize = 2048;
pub const MAX_SECRET_STATE_WORDS: usize = 2048;
pub const CODE_BASE: u64 = 0x8000_0000;
pub const CODE_PAGE_SIZE: u64 = 0x0000_1000;
pub const HALT_ADDR: u64 = 0x8000_1000;
pub const HALT_PAGE_SIZE: u64 = 0x0000_1000;
pub const CODE_SEG_SIZE: u64 = 0x0000_2000;
pub const STUB_PAGE_SIZE: u64 = 0x0000_1000;
pub const STUB_START_OFF: u64 = 0x0000_0200;
pub const STUB_VADDR_MIN: u64 = 0x5000_0000;
pub const STUB_VADDR_MAX_EXCL: u64 = 0x7f00_0000;
const LAUNCH_PAD_ADDR: u64 = 0x8000_1ff8;
pub const UNIMP_GUARD_WORD: u32 = 0x0000_0000;
const FRAME_NONCE_BYTES: usize = 8;
pub const MAX_INPUT_WORDS: usize = 1024;
pub const MAX_OUTPUT_WORDS: usize = 1024;
pub const MAX_EFFECTS: usize = 64;
const INIT_TABLE_FILE_OFF: usize = 0x0800;
pub const INIT_OUT_BYTES_OFF: i32 = -0x7b0;
pub const INIT_EFF_BYTES_OFF: i32 = -0x7a8;
const INIT_SEC_BYTES_OFF: i32 = -0x790;
const INIT_BYTES_OUT_OFF: i32 = -0x788;
const DEFAULT_QEMU_TIMEOUT: Duration = Duration::from_secs(10);
pub const MAX_QEMU_OUTPUT_BYTES: u64 = 64 * 1024;
pub const QEMU_RISCV64_CPU_FLAGS: &str = "rv64,c=false,zfa=false,zbb=true,v=true,vlen=128,zkr=true";
pub const QEMU_RISCV64_CPU_FLAGS_NO_ZKR: &str =
    "rv64,c=false,zfa=false,zbb=true,v=true,vlen=128,zkr=false";
pub const QEMU_RISCV64_CPU_FLAGS_SCALAR_ZKR: &str =
    "rv64,c=false,f=false,d=false,zfa=false,zbb=true,zkr=true";
pub const QEMU_RISCV64_CPU_FLAGS_SCALAR_NO_ZKR: &str =
    "rv64,c=false,f=false,d=false,zfa=false,zbb=true,zkr=false";
static TMP_ELF_SEQ: AtomicU64 = AtomicU64::new(0);

pub const fn is_compressed_rvc_word(w: u32) -> bool {
    (w & 0x3) != 0x3
}
pub const fn is_zkr_seed_word(w: u32) -> bool {
    (w & 0xffff_f07f) == 0x0150_1073
}
pub const fn is_forbidden_system_word(w: u32) -> bool {
    (w & 0x7f) == 0x73 && !is_zkr_seed_word(w)
}
pub const fn is_rvv_word(w: u32) -> bool {
    let (op, f3, vs1, vs2, vm, f6) = (
        w & 0x7f,
        (w >> 12) & 7,
        (w >> 15) & 0x1f,
        (w >> 20) & 0x1f,
        (w >> 25) & 1,
        w >> 26,
    );
    if op == 0x57 {
        match f3 {
            7 => (w >> 31) == 0,
            0 => f6 == 0 || f6 == 2,
            2 => f6 == 0x25 || f6 == 0 || (f6 == 0x10 && vm == 1 && vs1 == 0),
            3 | 4 => f6 == 0x17 && vm == 1 && vs2 == 0,
            _ => false,
        }
    } else if op == 0x07 || op == 0x27 {
        f3 == 7 && vs2 == 0 && vm == 1 && f6 == 0
    } else {
        false
    }
}
pub const fn is_forbidden_jalr_word(w: u32) -> bool {
    if (w & 0x7f) != 0x67 {
        return false;
    }
    let (rd, f3, rs1, imm12) = ((w >> 7) & 0x1f, (w >> 12) & 7, (w >> 15) & 0x1f, w >> 20);
    f3 != 0 || imm12 != 0 || rd != 0 || (rs1 != 1 && rs1 != 3)
}
pub const fn is_forbidden_fp_word(w: u32) -> bool {
    let (op, f3) = (w & 0x7f, (w >> 12) & 7);
    match op {
        0x43 | 0x47 | 0x4b | 0x4f | 0x53 => true,
        0x07 | 0x27 => !(f3 == 7 && ((w >> 20) & 0x1f) == 0 && (w >> 26) == 0),
        0x57 => f3 == 1 || f3 == 5,
        _ => false,
    }
}
pub fn select_qemu_cpu_flags(words: &[u32], allow_zkr: bool) -> &'static str {
    match (words.iter().any(|&w| is_rvv_word(w)), allow_zkr) {
        (false, false) => QEMU_RISCV64_CPU_FLAGS_SCALAR_NO_ZKR,
        (false, true) => QEMU_RISCV64_CPU_FLAGS_SCALAR_ZKR,
        (true, false) => QEMU_RISCV64_CPU_FLAGS_NO_ZKR,
        (true, true) => QEMU_RISCV64_CPU_FLAGS,
    }
}
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct EffectRecord {
    pub tag: u64,
    pub arg0: u64,
    pub arg1: u64,
    pub arg2: u64,
}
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
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PureRunOutput {
    pub scalar: u64,
    pub out_words: Vec<u64>,
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PureBytesRunOutput {
    pub scalar: u64,
    pub out_bytes: Vec<u8>,
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MachineRunOutput {
    pub status: u64,
    pub reply: u64,
    pub post_state: Vec<u64>,
    pub effects: Vec<EffectRecord>,
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ExtMachineRunOutput {
    pub status: u64,
    pub reply: u64,
    pub public_out: Vec<u64>,
    pub secret_state_bytes: Vec<u8>,
    pub effects: Vec<EffectRecord>,
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CompilerRunOutput {
    pub status: u64,
    pub out_len: u64,
    pub out_words: Vec<u64>,
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum VerifiedRunOutput {
    Pure(PureRunOutput),
    Machine(MachineRunOutput),
}
#[derive(Clone, Copy)]
enum BuildMode {
    Pure {
        meta_args: [u64; 5],
        out_words: usize,
        out_is_array: bool,
        bytes_out_cap: usize,
    },
    Machine {
        cmd: u64,
        args: [u64; 3],
        out_words: usize,
        max_effects: usize,
    },
    ExtMachine {
        cmd: u64,
        args: [u64; 3],
        public_out_words: usize,
        secret_state_words: usize,
        max_effects: usize,
    },
}
impl From<ElfMode> for BuildMode {
    fn from(m: ElfMode) -> Self {
        match m {
            ElfMode::Pure {
                meta_args,
                out_words,
                out_is_array,
            } => Self::Pure {
                meta_args,
                out_words,
                out_is_array,
                bytes_out_cap: 0,
            },
            ElfMode::Machine {
                cmd,
                args,
                out_words,
                max_effects,
            } => Self::Machine {
                cmd,
                args,
                out_words,
                max_effects,
            },
        }
    }
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ElfError {
    InvalidBinary {
        message: String,
    },
    InvalidInput {
        message: String,
    },
    Io {
        path: Option<PathBuf>,
        message: String,
    },
    QemuFailed {
        exit_code: Option<i32>,
        stderr: String,
    },
    QemuTimeout {
        timeout_ms: u64,
    },
    BadOutputLength {
        expected: usize,
        actual: usize,
    },
    EffectCountOverflow {
        returned: u64,
        max_effects: usize,
    },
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
            Self::QemuFailed { exit_code, stderr } => {
                write!(f, "qemu-riscv64 failed (code={exit_code:?}): {stderr}")
            }
            Self::QemuTimeout { timeout_ms } => {
                write!(f, "qemu-riscv64 timed out after {timeout_ms} ms")
            }
            Self::BadOutputLength { expected, actual } => write!(
                f,
                "qemu-riscv64 output length mismatch: expected {expected}, got {actual}"
            ),
            Self::EffectCountOverflow {
                returned,
                max_effects,
            } => write!(f, "effect_count {returned} > max_effects {max_effects}"),
        }
    }
}
impl std::error::Error for ElfError {}

fn validate_candidate_word(idx: usize, w: u32, allow_zkr: bool) -> Result<(), ElfError> {
    let err = |m: &str| {
        Err(ElfError::InvalidBinary {
            message: format!("program word {idx} (0x{w:08x}) {m}"),
        })
    };
    if is_compressed_rvc_word(w) {
        return err("uses forbidden 16-bit RVC compressed encoding (bits [1:0] != 0b11)");
    }
    if is_forbidden_system_word(w) {
        return err("uses forbidden RV64 SYSTEM opcode 0x73");
    }
    if !allow_zkr && is_zkr_seed_word(w) {
        return err("uses Zkr seed instruction without explicit Zkr allowance");
    }
    if is_forbidden_fp_word(w) {
        return err("uses forbidden floating-point instruction (F/D/Zfa/vector-FP)");
    }
    if is_forbidden_jalr_word(w) {
        return err("uses forbidden JALR encoding (only jalr x0, x1/x3, 0 allowed)");
    }
    Ok(())
}

fn validate_static_branch_targets(words: &[u32], profile: Rv64ElfProfile) -> Result<(), ElfError> {
    let halt_guard_start = profile.halt_addr() + 4;
    let halt_guard_end = CODE_BASE + profile.code_seg_size();
    let launch_guard = profile
        .extra_launch_page_vaddr()
        .map(|v| v..v + HALT_PAGE_SIZE);
    for (idx, &w) in words.iter().enumerate() {
        let (op, pc) = (w & 0x7f, CODE_BASE + (idx as u64) * 4);
        let target = if op == 0x6f {
            let u = (((w >> 31) & 1) << 20)
                | (((w >> 12) & 0xff) << 12)
                | (((w >> 20) & 1) << 11)
                | (((w >> 21) & 0x3ff) << 1);
            Some(pc.wrapping_add_signed((((u as i32) << 11) >> 11) as i64))
        } else if op == 0x63 {
            let u = (((w >> 31) & 1) << 12)
                | (((w >> 7) & 1) << 11)
                | (((w >> 25) & 0x3f) << 5)
                | (((w >> 8) & 0xf) << 1);
            Some(pc.wrapping_add_signed((((u as i32) << 19) >> 19) as i64))
        } else {
            None
        };
        if let Some(t) = target
            && ((halt_guard_start..halt_guard_end).contains(&t)
                || launch_guard.as_ref().is_some_and(|r| r.contains(&t)))
        {
            return Err(ElfError::InvalidBinary {
                message: format!(
                    "word {idx} (0x{w:08x}) targets protected trampoline address 0x{t:08x}"
                ),
            });
        }
    }
    Ok(())
}

pub fn decode_program_bytes_for_limit(
    bytes: &[u8],
    allow_zkr: bool,
    max_words: usize,
) -> Result<Vec<u32>, ElfError> {
    if bytes.is_empty() || !bytes.len().is_multiple_of(4) || bytes.len() / 4 > max_words {
        return Err(ElfError::InvalidBinary {
            message: format!(
                "invalid program binary length ({} bytes; max {} words)",
                bytes.len(),
                max_words
            ),
        });
    }
    let (chunks, _) = bytes.as_chunks::<4>();
    let mut words = Vec::with_capacity(chunks.len());
    for (i, &c) in chunks.iter().enumerate() {
        let w = u32::from_le_bytes(c);
        validate_candidate_word(i, w, allow_zkr)?;
        words.push(w);
    }
    Ok(words)
}
pub fn decode_program_bytes_with_zkr(bytes: &[u8], allow_zkr: bool) -> Result<Vec<u32>, ElfError> {
    decode_program_bytes_for_limit(bytes, allow_zkr, MAX_PROGRAM_WORDS)
}
pub fn decode_program_bytes(bytes: &[u8]) -> Result<Vec<u32>, ElfError> {
    decode_program_bytes_with_zkr(bytes, false)
}
pub fn read_program_file_for_limit(
    path: &Path,
    allow_zkr: bool,
    max_words: usize,
) -> Result<(Vec<u8>, Vec<u32>), ElfError> {
    let bytes = fs::read(path).map_err(|e| ElfError::Io {
        path: Some(path.to_path_buf()),
        message: e.to_string(),
    })?;
    let words = decode_program_bytes_for_limit(&bytes, allow_zkr, max_words)?;
    Ok((bytes, words))
}
pub fn read_program_file_with_zkr(
    path: &Path,
    allow_zkr: bool,
) -> Result<(Vec<u8>, Vec<u32>), ElfError> {
    read_program_file_for_limit(path, allow_zkr, MAX_PROGRAM_WORDS)
}
pub fn read_program_file(path: &Path) -> Result<(Vec<u8>, Vec<u32>), ElfError> {
    read_program_file_with_zkr(path, false)
}
pub fn encode_program_bytes(words: &[u32]) -> Vec<u8> {
    words.iter().flat_map(|w| w.to_le_bytes()).collect()
}

const fn stub_lui(rd: u32, imm20: u32) -> u32 {
    ((imm20 & 0x000f_ffff) << 12) | ((rd & 0x1f) << 7) | 0x37
}
pub const fn stub_addi(rd: u32, rs1: u32, imm12: i32) -> u32 {
    (((imm12 as u32) & 0xfff) << 20) | ((rs1 & 0x1f) << 15) | ((rd & 0x1f) << 7) | 0x13
}
pub const fn stub_ld(rd: u32, rs1: u32, imm12: i32) -> u32 {
    (((imm12 as u32) & 0xfff) << 20) | ((rs1 & 0x1f) << 15) | (3 << 12) | ((rd & 0x1f) << 7) | 0x03
}
pub const fn stub_sd(rs1: u32, rs2: u32, imm12: i32) -> u32 {
    let u = (imm12 as u32) & 0xfff;
    ((u >> 5) << 25)
        | ((rs2 & 0x1f) << 20)
        | ((rs1 & 0x1f) << 15)
        | (3 << 12)
        | ((u & 0x1f) << 7)
        | 0x23
}
const fn stub_jal(rd: u32, imm21: i32) -> u32 {
    let u = (imm21 as u32) & 0x1f_ffff;
    (((u >> 20) & 1) << 31)
        | (((u >> 1) & 0x3ff) << 21)
        | (((u >> 11) & 1) << 20)
        | (((u >> 12) & 0xff) << 12)
        | ((rd & 0x1f) << 7)
        | 0x6f
}
const fn stub_jalr(rd: u32, rs1: u32, imm12: i32) -> u32 {
    (((imm12 as u32) & 0xfff) << 20) | ((rs1 & 0x1f) << 15) | ((rd & 0x1f) << 7) | 0x67
}
const fn stub_slli(rd: u32, rs1: u32, sh: u32) -> u32 {
    ((sh & 0x3f) << 20) | ((rs1 & 0x1f) << 15) | (1 << 12) | ((rd & 0x1f) << 7) | 0x13
}
const STUB_ECALL: u32 = 0x0000_0073;

fn push_load_imm64(out: &mut Vec<u32>, rd: u32, val: u64) {
    out.push(stub_addi(rd, 0, ((val >> 55) & 0x1ff) as i32));
    for sh in [44u32, 33, 22, 11, 0] {
        out.push(stub_slli(rd, rd, 11));
        out.push(stub_addi(rd, rd, ((val >> sh) & 0x7ff) as i32));
    }
}

fn sample_per_run_elf_secrets() -> Result<(u64, u64, u64), ElfError> {
    let mut rnd = [0u8; 24];
    File::open("/dev/urandom")
        .and_then(|mut f| f.read_exact(&mut rnd))
        .map_err(|e| ElfError::Io {
            path: Some(PathBuf::from("/dev/urandom")),
            message: e.to_string(),
        })?;
    let (min_p, max_p) = (STUB_VADDR_MIN >> 12, STUB_VADDR_MAX_EXCL >> 12);
    let stub_vaddr =
        (min_p + (u64::from_le_bytes(rnd[0..8].try_into().unwrap()) % (max_p - min_p))) << 12;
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

fn put_u16(b: &mut [u8], o: usize, v: u16) {
    b[o..o + 2].copy_from_slice(&v.to_le_bytes());
}
fn put_u32(b: &mut [u8], o: usize, v: u32) {
    b[o..o + 4].copy_from_slice(&v.to_le_bytes());
}
fn put_u64(b: &mut [u8], o: usize, v: u64) {
    b[o..o + 8].copy_from_slice(&v.to_le_bytes());
}
fn write_phdr_sized(
    b: &mut [u8],
    o: usize,
    flags: u32,
    foff: u64,
    vaddr: u64,
    filesz: u64,
    memsz: u64,
) {
    put_u32(b, o, 1);
    put_u32(b, o + 4, flags);
    put_u64(b, o + 8, foff);
    put_u64(b, o + 16, vaddr);
    put_u64(b, o + 24, vaddr);
    put_u64(b, o + 32, filesz);
    put_u64(b, o + 40, memsz);
    put_u64(b, o + 48, 0x1000);
}
fn write_phdr(b: &mut [u8], o: usize, flags: u32, foff: u64, vaddr: u64, sz: u64) {
    write_phdr_sized(b, o, flags, foff, vaddr, sz, sz);
}

type FramedElfOutput = (Vec<u8>, [u8; FRAME_NONCE_BYTES], [u8; FRAME_NONCE_BYTES]);

fn build_static_elf64_framed_for_profile(
    profile: Rv64ElfProfile,
    words: &[u32],
    input_words: &[u64],
    mode: BuildMode,
    allow_zkr: bool,
    extended_entropy: Option<&[u64]>,
) -> Result<FramedElfOutput, ElfError> {
    let max_words = profile.max_program_words();
    if words.is_empty() || words.len() > max_words {
        return Err(ElfError::InvalidBinary {
            message: format!("word count {} outside 1..={max_words}", words.len()),
        });
    }
    for (i, &w) in words.iter().enumerate() {
        validate_candidate_word(i, w, allow_zkr)?;
    }
    validate_static_branch_targets(words, profile)?;
    let max_in = profile.max_input_words();
    if input_words.len() > max_in {
        return Err(ElfError::InvalidInput {
            message: format!("input words {} > {max_in}", input_words.len()),
        });
    }
    let max_out = profile.max_output_words();
    match mode {
        BuildMode::Pure {
            out_words,
            out_is_array,
            bytes_out_cap,
            ..
        } if (out_is_array && out_words > max_out) || bytes_out_cap > MAX_EXT_BYTES_LEN => {
            return Err(ElfError::InvalidInput {
                message: "pure out_words/bytes_out_cap overflow".into(),
            });
        }
        BuildMode::Machine {
            out_words,
            max_effects,
            ..
        } if out_words > max_out || max_effects > MAX_EFFECTS => {
            return Err(ElfError::InvalidInput {
                message: "machine out_words/max_effects overflow".into(),
            });
        }
        BuildMode::ExtMachine {
            public_out_words,
            secret_state_words,
            max_effects,
            ..
        } if public_out_words > MAX_PUBLIC_OUT_WORDS
            || secret_state_words > MAX_SECRET_STATE_WORDS
            || max_effects > MAX_EFFECTS =>
        {
            return Err(ElfError::InvalidInput {
                message: "ext machine region/max_effects overflow".into(),
            });
        }
        _ => {}
    }
    if extended_entropy.is_some_and(|e| e.len() > MAX_EXT_ENTROPY_WORDS) {
        return Err(ElfError::InvalidInput {
            message: "extended entropy overflow".into(),
        });
    }

    let ent_len = extended_entropy.map_or(0, <[u64]>::len);
    let use_extended = extended_entropy.is_some()
        || matches!(
            mode,
            BuildMode::ExtMachine { .. }
                | BuildMode::Pure {
                    bytes_out_cap: 1..,
                    ..
                }
        );
    if use_extended && profile != Rv64ElfProfile::Standard64k {
        return Err(ElfError::InvalidInput {
            message: "extended RAM mode is only supported for Standard64k profile".into(),
        });
    }

    let (stub_vaddr, prefix, suffix) = sample_per_run_elf_secrets()?;
    let ram_sz = if use_extended {
        EXT_RAM_SIZE
    } else {
        profile.ram_size()
    };
    let ram_filesz = if profile == Rv64ElfProfile::Standard64k {
        ram_sz
    } else {
        let needed = (input_words.len() as u64).saturating_mul(8).max(1);
        needed.div_ceil(0x1000) * 0x1000
    };
    let code_page_size = profile.code_page_size();
    let halt_addr = profile.halt_addr();
    let out_base = profile.out_base();
    let effect_base = profile.effect_base();
    let init_sp = if use_extended && matches!(mode, BuildMode::Pure { .. }) {
        EXT_INIT_SP
    } else {
        profile.init_sp()
    };
    let extra_launch_vaddr = profile.extra_launch_page_vaddr();
    let phnum: u16 = if extra_launch_vaddr.is_some() { 6 } else { 5 };
    let (hdr, code_off) = (
        ELF_HDR_SIZE as usize,
        ELF_HDR_SIZE as usize + ram_filesz as usize,
    );
    let (halt_off, stub_off) = (
        code_off + code_page_size as usize,
        code_off + code_page_size as usize + HALT_PAGE_SIZE as usize,
    );
    let launch_page_off = stub_off + STUB_PAGE_SIZE as usize;
    let total_size = if extra_launch_vaddr.is_some() {
        launch_page_off + HALT_PAGE_SIZE as usize
    } else {
        launch_page_off
    };
    let mut img = vec![0u8; total_size];
    img[0..8].copy_from_slice(&[0x7f, b'E', b'L', b'F', 2, 1, 1, 0]);
    put_u16(&mut img, 16, 2);
    put_u16(&mut img, 18, 243);
    put_u32(&mut img, 20, 1);
    put_u64(&mut img, 24, stub_vaddr + STUB_START_OFF);
    put_u64(&mut img, 32, 64);
    put_u16(&mut img, 52, 64);
    put_u16(&mut img, 54, 56);
    put_u16(&mut img, 56, phnum);
    write_phdr(&mut img, 64, 4, 0, ELF_HDR_VADDR, ELF_HDR_SIZE);
    write_phdr_sized(&mut img, 120, 6, ELF_HDR_SIZE, RAM_BASE, ram_filesz, ram_sz);
    write_phdr(&mut img, 176, 5, code_off as u64, CODE_BASE, code_page_size);
    write_phdr(&mut img, 232, 1, halt_off as u64, halt_addr, HALT_PAGE_SIZE);
    write_phdr(
        &mut img,
        288,
        1,
        stub_off as u64,
        stub_vaddr,
        STUB_PAGE_SIZE,
    );
    if let Some(lp_vaddr) = extra_launch_vaddr {
        write_phdr(
            &mut img,
            344,
            1,
            launch_page_off as u64,
            lp_vaddr,
            HALT_PAGE_SIZE,
        );
    }

    let has_ent = ent_len > 0;
    let (a1, a2, a3, a4, a5, a6, a7, ob, eb, s2, s3, sb, bb) = match mode {
        BuildMode::Pure {
            meta_args: m,
            out_words,
            out_is_array,
            bytes_out_cap,
        } => (
            m[0],
            m[1],
            m[2],
            m[3],
            m[4],
            out_base,
            if has_ent { EXT_ENTROPY_BASE } else { 0 },
            if out_is_array {
                out_words as u64 * 8
            } else {
                0
            },
            0,
            if has_ent { ent_len as u64 } else { 0 },
            0,
            0,
            if bytes_out_cap > 0 {
                8 + bytes_out_cap as u64
            } else {
                0
            },
        ),
        BuildMode::Machine {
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
            out_base,
            effect_base,
            out_words as u64 * 8,
            max_effects as u64 * 32,
            if has_ent { EXT_ENTROPY_BASE } else { 0 },
            if has_ent { ent_len as u64 } else { 0 },
            0,
            0,
        ),
        BuildMode::ExtMachine {
            cmd,
            args,
            public_out_words,
            secret_state_words,
            max_effects,
        } => (
            input_words.len() as u64,
            cmd,
            args[0],
            args[1],
            args[2],
            out_base,
            effect_base,
            public_out_words as u64 * 8,
            max_effects as u64 * 32,
            if has_ent { EXT_ENTROPY_BASE } else { 0 },
            if has_ent { ent_len as u64 } else { 0 },
            secret_state_words as u64 * 8,
            0,
        ),
    };
    for (i, &v) in [
        halt_addr, init_sp, IN_BASE, a1, a2, a3, a4, a5, a6, a7, ob, eb, s2, s3, sb, bb,
    ]
    .iter()
    .enumerate()
    {
        put_u64(&mut img, INIT_TABLE_FILE_OFF + i * 8, v);
    }
    for (i, &v) in input_words.iter().enumerate() {
        put_u64(&mut img, hdr + i * 8, v);
    }
    if let Some(ent) = extended_entropy {
        let eo = hdr + (EXT_ENTROPY_BASE - RAM_BASE) as usize;
        for (i, &v) in ent.iter().enumerate() {
            put_u64(&mut img, eo + i * 8, v);
        }
    }
    for (i, &w) in words.iter().enumerate() {
        put_u32(&mut img, code_off + i * 4, w);
    }
    for i in words.len()..(code_page_size / 4) as usize {
        put_u32(&mut img, code_off + i * 4, UNIMP_GUARD_WORD);
    }

    let pidx = stub_vaddr >> 12;
    let mut lo12 = (pidx & 0xfff) as i32;
    if lo12 >= 0x800 {
        lo12 -= 0x1000;
    }
    let hi20 = ((pidx as i64 - lo12 as i64) >> 12) as u32;
    for (i, &w) in [
        stub_lui(5, hi20),
        stub_addi(5, 5, lo12),
        stub_slli(5, 5, 12),
        stub_jalr(0, 5, 0),
    ]
    .iter()
    .enumerate()
    {
        put_u32(&mut img, halt_off + i * 4, w);
    }
    let (launch_pad_addr, launch_pad_file_off) = match extra_launch_vaddr {
        Some(lp_vaddr) => (
            lp_vaddr + HALT_PAGE_SIZE - 8,
            launch_page_off + (HALT_PAGE_SIZE - 8) as usize,
        ),
        None => {
            let loff = (LAUNCH_PAD_ADDR - HALT_ADDR) as usize;
            (halt_addr + loff as u64, halt_off + loff)
        }
    };
    let launch_disp = CODE_BASE as i64 - (launch_pad_addr + 4) as i64;
    debug_assert!((-0x10_0000..=0x0f_fffe).contains(&launch_disp) && launch_disp % 2 == 0);
    put_u32(&mut img, launch_pad_file_off, stub_addi(5, 0, 0));
    put_u32(
        &mut img,
        launch_pad_file_off + 4,
        stub_jal(0, launch_disp as i32),
    );
    let rb_hi = (RAM_BASE >> 12) as u32;
    let mut ep = vec![
        stub_lui(5, rb_hi),
        stub_sd(5, 10, 0),
        stub_sd(5, 11, 8),
        stub_sd(5, 12, 16),
    ];
    let emit_region = |ep: &mut Vec<u32>, base: u64, len_off: i32| {
        ep.extend_from_slice(&[
            stub_lui(5, rb_hi),
            stub_addi(10, 0, 1),
            stub_lui(11, (base >> 12) as u32),
            stub_ld(12, 5, len_off),
            stub_addi(17, 0, 64),
            STUB_ECALL,
        ])
    };
    push_load_imm64(&mut ep, 6, prefix);
    ep.push(stub_sd(5, 6, 24));
    push_load_imm64(&mut ep, 7, suffix);
    ep.push(stub_sd(5, 7, 32));
    ep.extend_from_slice(&[
        stub_addi(10, 0, 1),
        stub_addi(11, 5, 24),
        stub_addi(12, 0, 8),
        stub_addi(17, 0, 64),
        STUB_ECALL,
    ]);
    match mode {
        BuildMode::Pure {
            out_words,
            out_is_array,
            bytes_out_cap,
            ..
        } => {
            ep.extend_from_slice(&[
                stub_lui(5, rb_hi),
                stub_addi(10, 0, 1),
                stub_addi(11, 5, 0),
                stub_addi(12, 0, 8),
                stub_addi(17, 0, 64),
                STUB_ECALL,
            ]);
            if out_is_array && out_words > 0 {
                emit_region(&mut ep, out_base, INIT_OUT_BYTES_OFF);
            }
            if bytes_out_cap > 0 {
                emit_region(&mut ep, EXT_BYTES_OUT_BASE, INIT_BYTES_OUT_OFF);
            }
        }
        BuildMode::Machine {
            out_words,
            max_effects,
            ..
        } => {
            ep.extend_from_slice(&[
                stub_lui(5, rb_hi),
                stub_addi(10, 0, 1),
                stub_addi(11, 5, 0),
                stub_addi(12, 0, 24),
                stub_addi(17, 0, 64),
                STUB_ECALL,
            ]);
            if out_words > 0 {
                emit_region(&mut ep, out_base, INIT_OUT_BYTES_OFF);
            }
            if max_effects > 0 {
                emit_region(&mut ep, effect_base, INIT_EFF_BYTES_OFF);
            }
        }
        BuildMode::ExtMachine {
            public_out_words,
            secret_state_words,
            max_effects,
            ..
        } => {
            ep.extend_from_slice(&[
                stub_lui(5, rb_hi),
                stub_addi(10, 0, 1),
                stub_addi(11, 5, 0),
                stub_addi(12, 0, 24),
                stub_addi(17, 0, 64),
                STUB_ECALL,
            ]);
            if public_out_words > 0 {
                emit_region(&mut ep, PUBLIC_OUT_BASE, INIT_OUT_BYTES_OFF);
            }
            if secret_state_words > 0 {
                emit_region(&mut ep, SECRET_STATE_BASE, INIT_SEC_BYTES_OFF);
            }
            if max_effects > 0 {
                emit_region(&mut ep, effect_base, INIT_EFF_BYTES_OFF);
            }
        }
    }
    ep.extend_from_slice(&[
        stub_lui(5, rb_hi),
        stub_addi(10, 0, 1),
        stub_addi(11, 5, 32),
        stub_addi(12, 0, 8),
        stub_addi(17, 0, 64),
        STUB_ECALL,
        stub_addi(10, 0, 0),
        stub_addi(17, 0, 93),
        STUB_ECALL,
    ]);
    for (i, &w) in ep.iter().enumerate() {
        put_u32(&mut img, stub_off + i * 4, w);
    }
    let mut boot: Vec<u32> = (3u32..=9)
        .chain(20u32..=31)
        .map(|r| stub_addi(r, 0, 0))
        .collect();
    boot.push(stub_lui(5, rb_hi));
    for (r, off) in [
        (1, -0x800),
        (2, -0x7f8),
        (10, -0x7f0),
        (11, -0x7e8),
        (12, -0x7e0),
        (13, -0x7d8),
        (14, -0x7d0),
        (15, -0x7c8),
        (16, -0x7c0),
        (17, -0x7b8),
        (18, -0x7a0),
        (19, -0x798),
    ] {
        boot.push(stub_ld(r, 5, off));
    }
    push_load_imm64(&mut boot, 5, launch_pad_addr);
    boot.push(stub_jalr(0, 5, 0));
    for (i, &w) in boot.iter().enumerate() {
        put_u32(&mut img, stub_off + STUB_START_OFF as usize + i * 4, w);
    }
    Ok((img, prefix.to_le_bytes(), suffix.to_le_bytes()))
}
fn build_static_elf64_framed_with_ext_ram(
    words: &[u32],
    input_words: &[u64],
    mode: BuildMode,
    allow_zkr: bool,
    extended_entropy: Option<&[u64]>,
) -> Result<FramedElfOutput, ElfError> {
    build_static_elf64_framed_for_profile(
        Rv64ElfProfile::Standard64k,
        words,
        input_words,
        mode,
        allow_zkr,
        extended_entropy,
    )
}
pub fn build_static_elf64_for_profile(
    profile: Rv64ElfProfile,
    words: &[u32],
    input_words: &[u64],
    mode: ElfMode,
    allow_zkr: bool,
) -> Result<Vec<u8>, ElfError> {
    build_static_elf64_framed_for_profile(profile, words, input_words, mode.into(), allow_zkr, None)
        .map(|(img, _, _)| img)
}
pub fn build_static_elf64_with_zkr(
    words: &[u32],
    input_words: &[u64],
    mode: ElfMode,
    allow_zkr: bool,
) -> Result<Vec<u8>, ElfError> {
    build_static_elf64_for_profile(
        Rv64ElfProfile::Standard64k,
        words,
        input_words,
        mode,
        allow_zkr,
    )
}
pub fn build_static_elf64(
    words: &[u32],
    input_words: &[u64],
    mode: ElfMode,
) -> Result<Vec<u8>, ElfError> {
    build_static_elf64_with_zkr(words, input_words, mode, false)
}

// Pure safe Rust Linux seccomp-bpf filter (`bwrap --seccomp 0`, zero `unsafe`).
const BPF_LD_W_ABS: u16 = 0x20;
const BPF_JMP_JEQ_K: u16 = 0x15;
const BPF_JMP_JSET_K: u16 = 0x45;
const BPF_RET_K: u16 = 0x06;
const SECCOMP_RET_KILL_PROCESS: u32 = 0x8000_0000;
const SECCOMP_RET_ALLOW: u32 = 0x7fff_0000;
const OPENAT_FORBIDDEN_WRITE_FLAGS: u32 = 0x0040_0643;

fn push_bpf(buf: &mut Vec<u8>, code: u16, jt: u8, jf: u8, k: u32) {
    buf.extend_from_slice(&code.to_le_bytes());
    buf.push(jt);
    buf.push(jf);
    buf.extend_from_slice(&k.to_le_bytes());
}

pub fn build_qemu_seccomp_bpf() -> Result<Vec<u8>, ElfError> {
    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    const ARCH: (u32, u32, &[u32]) = (
        0xc000_003e,
        257,
        &[
            0, 1, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 17, 20, 21, 24, 28, 35, 39, 59, 60, 61,
            63, 89, 99, 102, 104, 107, 108, 131, 158, 186, 202, 218, 228, 230, 231, 234, 262, 267,
            273, 302, 318, 334, 435,
        ],
    );
    #[cfg(all(target_os = "linux", target_arch = "aarch64"))]
    const ARCH: (u32, u32, &[u32]) = (
        0xc000_00b7,
        56,
        &[
            48, 57, 62, 63, 64, 66, 67, 78, 79, 80, 93, 94, 96, 98, 99, 101, 113, 115, 124, 131,
            132, 134, 135, 139, 160, 172, 174, 175, 176, 177, 178, 179, 214, 215, 221, 222, 226,
            233, 260, 261, 278, 293, 435,
        ],
    );
    #[cfg(not(all(
        target_os = "linux",
        any(target_arch = "x86_64", target_arch = "aarch64")
    )))]
    return Err(ElfError::Io {
        path: None,
        message: "seccomp-bpf only supported on Linux x86_64/aarch64".into(),
    });
    #[cfg(all(
        target_os = "linux",
        any(target_arch = "x86_64", target_arch = "aarch64")
    ))]
    {
        let (audit_arch, openat_nr, allow) = ARCH;
        let mut bpf = Vec::with_capacity((allow.len() + 14) * 8);
        push_bpf(&mut bpf, BPF_LD_W_ABS, 0, 0, 4);
        push_bpf(&mut bpf, BPF_JMP_JEQ_K, 1, 0, audit_arch);
        push_bpf(&mut bpf, BPF_RET_K, 0, 0, SECCOMP_RET_KILL_PROCESS);
        push_bpf(&mut bpf, BPF_LD_W_ABS, 0, 0, 0);
        push_bpf(&mut bpf, BPF_JMP_JEQ_K, 0, 6, openat_nr);
        push_bpf(&mut bpf, BPF_LD_W_ABS, 0, 0, 36);
        push_bpf(&mut bpf, BPF_JMP_JEQ_K, 0, 3, 0);
        push_bpf(&mut bpf, BPF_LD_W_ABS, 0, 0, 32);
        push_bpf(&mut bpf, BPF_JMP_JSET_K, 1, 0, OPENAT_FORBIDDEN_WRITE_FLAGS);
        push_bpf(&mut bpf, BPF_RET_K, 0, 0, SECCOMP_RET_ALLOW);
        push_bpf(&mut bpf, BPF_RET_K, 0, 0, SECCOMP_RET_KILL_PROCESS);
        for (i, &nr) in allow.iter().enumerate() {
            push_bpf(
                &mut bpf,
                BPF_JMP_JEQ_K,
                u8::try_from(allow.len() - i).expect("seccomp jump fits u8"),
                0,
                nr,
            );
        }
        push_bpf(&mut bpf, BPF_RET_K, 0, 0, SECCOMP_RET_KILL_PROCESS);
        push_bpf(&mut bpf, BPF_RET_K, 0, 0, SECCOMP_RET_ALLOW);
        Ok(bpf)
    }
}

fn alloc_temp_file(
    prefix: &str,
    suffix: &str,
    mode: u32,
    read: bool,
) -> Result<(PathBuf, File), ElfError> {
    let dir = std::env::temp_dir();
    for _ in 0..64 {
        let p = dir.join(format!(
            "wrela_{prefix}_{}_{}.{suffix}",
            std::process::id(),
            TMP_ELF_SEQ.fetch_add(1, Ordering::Relaxed)
        ));
        match OpenOptions::new()
            .create_new(true)
            .read(read)
            .write(true)
            .mode(mode)
            .open(&p)
        {
            Ok(f) => return Ok((p, f)),
            Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => continue,
            Err(e) => {
                return Err(ElfError::Io {
                    path: Some(p),
                    message: e.to_string(),
                });
            }
        }
    }
    Err(ElfError::Io {
        path: Some(dir),
        message: format!("failed to allocate temp {prefix} file"),
    })
}

fn find_exe(bin: &str) -> Option<PathBuf> {
    std::env::split_paths(&std::env::var_os("PATH")?)
        .map(|d| d.join(bin))
        .find(|p| p.is_file())
}

pub fn exec_raw_elf_in_seccomp_bwrap(
    elf_bytes: &[u8],
    cpu_flags: &str,
    timeout: Duration,
) -> Result<Vec<u8>, ElfError> {
    let bwrap = find_exe("bwrap").ok_or_else(|| ElfError::Io {
        path: None,
        message: "`bwrap` not found on PATH".into(),
    })?;
    let qemu = find_exe("qemu-riscv64").ok_or_else(|| ElfError::Io {
        path: None,
        message: "`qemu-riscv64` not found on PATH".into(),
    })?;
    let prlimit = find_exe("prlimit").ok_or_else(|| ElfError::Io {
        path: None,
        message: "`prlimit` not found on PATH".into(),
    })?;
    let bpf_bytes = build_qemu_seccomp_bpf()?;
    let (bpf_path, mut bpf_fd) = alloc_temp_file("seccomp", "bpf", 0o600, true)?;
    let bpf_res = bpf_fd
        .write_all(&bpf_bytes)
        .and_then(|()| bpf_fd.seek(SeekFrom::Start(0)));
    let _ = fs::remove_file(&bpf_path);
    bpf_res.map_err(|e| ElfError::Io {
        path: Some(bpf_path),
        message: e.to_string(),
    })?;

    let (elf_path, mut elf_file) = alloc_temp_file("run", "elf", 0o700, false)?;
    if let Err(e) = elf_file.write_all(elf_bytes) {
        drop(elf_file);
        let _ = fs::remove_file(&elf_path);
        return Err(ElfError::Io {
            path: Some(elf_path),
            message: e.to_string(),
        });
    }
    drop(elf_file);

    let mut bargs: Vec<OsString> = Vec::new();
    for d in ["/usr", "/lib", "/lib64", "/bin"] {
        if Path::new(d).exists() {
            bargs.extend(["--ro-bind".into(), d.into(), d.into()]);
        }
    }
    bargs.extend([
        "--size".into(),
        "16777216".into(),
        "--tmpfs".into(),
        "/tmp".into(),
        "--dev".into(),
        "/dev".into(),
        "--proc".into(),
        "/proc".into(),
        "--clearenv".into(),
    ]);
    for extra in [
        Some(qemu.clone()),
        fs::canonicalize(&qemu).ok().filter(|c| c != &qemu),
        Some(prlimit.clone()),
        fs::canonicalize(&prlimit).ok().filter(|c| c != &prlimit),
    ]
    .into_iter()
    .flatten()
    {
        if !["/usr", "/lib", "/lib64", "/bin"]
            .iter()
            .any(|d| extra.starts_with(d))
            && let Some(p) = extra.parent()
        {
            bargs.extend([
                "--ro-bind".into(),
                p.as_os_str().to_os_string(),
                p.as_os_str().to_os_string(),
            ]);
        }
    }
    bargs.extend([
        "--ro-bind".into(),
        elf_path.as_os_str().to_os_string(),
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
        "--seccomp".into(),
        "0".into(),
        "--".into(),
        prlimit.as_os_str().to_os_string(),
        "--as=8589934592".into(),
        "--fsize=16777216".into(),
        "--nproc=64".into(),
        "--".into(),
        qemu.as_os_str().to_os_string(),
        "-cpu".into(),
        cpu_flags.into(),
        "/tmp/prog.elf".into(),
    ]);
    let refs: Vec<&OsStr> = bargs.iter().map(OsString::as_os_str).collect();
    let res = run_cmd_with_stdin(bwrap.as_os_str(), &refs, Stdio::from(bpf_fd), timeout);
    let _ = fs::remove_file(&elf_path);
    res
}

fn run_cmd_with_stdin(
    program: &OsStr,
    args: &[&OsStr],
    stdin: Stdio,
    timeout: Duration,
) -> Result<Vec<u8>, ElfError> {
    let mut child = Command::new(program)
        .env_clear()
        .args(args)
        .stdin(stdin)
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|e| ElfError::Io {
            path: None,
            message: format!("failed to spawn '{}': {e}", Path::new(program).display()),
        })?;
    let (op, ep) = (child.stdout.take().unwrap(), child.stderr.take().unwrap());
    let oh = thread::spawn(move || {
        let mut b = Vec::new();
        let _ = op.take(MAX_QEMU_OUTPUT_BYTES + 1).read_to_end(&mut b);
        b
    });
    let eh = thread::spawn(move || {
        let mut b = Vec::new();
        let _ = ep.take(MAX_QEMU_OUTPUT_BYTES).read_to_end(&mut b);
        b
    });
    let start = Instant::now();
    let status = loop {
        match child.try_wait() {
            Ok(Some(st)) => break st,
            Ok(None) if start.elapsed() >= timeout => {
                let _ = child.kill();
                let _ = child.wait();
                let _ = oh.join();
                let _ = eh.join();
                return Err(ElfError::QemuTimeout {
                    timeout_ms: timeout.as_millis() as u64,
                });
            }
            Ok(None) => thread::sleep(Duration::from_millis(5)),
            Err(e) => {
                let _ = child.kill();
                let _ = child.wait();
                let _ = oh.join();
                let _ = eh.join();
                return Err(ElfError::Io {
                    path: None,
                    message: e.to_string(),
                });
            }
        }
    };
    let (stdout, stderr) = (oh.join().unwrap_or_default(), eh.join().unwrap_or_default());
    if !status.success() {
        return Err(ElfError::QemuFailed {
            exit_code: status.code(),
            stderr: String::from_utf8_lossy(&stderr).into_owned(),
        });
    }
    Ok(stdout)
}

fn unwrap_framed<'a>(
    raw: &'a [u8],
    payload_len: usize,
    pfx: &[u8; 8],
    sfx: &[u8; 8],
) -> Result<&'a [u8], ElfError> {
    let total = 16 + payload_len;
    if raw.len() != total {
        return Err(ElfError::BadOutputLength {
            expected: total,
            actual: raw.len(),
        });
    }
    if &raw[..8] != pfx || &raw[total - 8..] != sfx {
        return Err(ElfError::InvalidBinary {
            message: "QEMU stdout framing nonce mismatch".into(),
        });
    }
    Ok(&raw[8..total - 8])
}

fn read_u64_le(buf: &[u8], off: usize) -> u64 {
    u64::from_le_bytes(buf[off..off + 8].try_into().unwrap())
}

pub fn run_verified_binary_for_profile(
    profile: Rv64ElfProfile,
    words: &[u32],
    input_words: &[u64],
    mode: ElfMode,
    allow_zkr: bool,
) -> Result<VerifiedRunOutput, ElfError> {
    let (elf, pfx, sfx) = build_static_elf64_framed_for_profile(
        profile,
        words,
        input_words,
        mode.into(),
        allow_zkr,
        None,
    )?;
    let raw = exec_raw_elf_in_seccomp_bwrap(
        &elf,
        select_qemu_cpu_flags(words, allow_zkr),
        DEFAULT_QEMU_TIMEOUT,
    )?;
    match mode {
        ElfMode::Pure {
            out_words,
            out_is_array,
            ..
        } => {
            let out = unwrap_framed(
                &raw,
                8 + if out_is_array { out_words * 8 } else { 0 },
                &pfx,
                &sfx,
            )?;
            let arr = if out_is_array {
                (0..out_words)
                    .map(|i| read_u64_le(out, 8 + i * 8))
                    .collect()
            } else {
                Vec::new()
            };
            Ok(VerifiedRunOutput::Pure(PureRunOutput {
                scalar: read_u64_le(out, 0),
                out_words: arr,
            }))
        }
        ElfMode::Machine {
            out_words,
            max_effects,
            ..
        } => {
            let out = unwrap_framed(&raw, 24 + out_words * 8 + max_effects * 32, &pfx, &sfx)?;
            let (status, reply, ec) = (
                read_u64_le(out, 0),
                read_u64_le(out, 8),
                read_u64_le(out, 16),
            );
            let post_state = (0..out_words)
                .map(|i| read_u64_le(out, 24 + i * 8))
                .collect();
            let effects = parse_effects(out, 24 + out_words * 8, ec, max_effects)?;
            Ok(VerifiedRunOutput::Machine(MachineRunOutput {
                status,
                reply,
                post_state,
                effects,
            }))
        }
    }
}

pub fn run_verified_binary_with_zkr(
    words: &[u32],
    input_words: &[u64],
    mode: ElfMode,
    allow_zkr: bool,
) -> Result<VerifiedRunOutput, ElfError> {
    run_verified_binary_for_profile(
        Rv64ElfProfile::Standard64k,
        words,
        input_words,
        mode,
        allow_zkr,
    )
}

pub fn run_verified_binary(
    words: &[u32],
    input_words: &[u64],
    mode: ElfMode,
) -> Result<VerifiedRunOutput, ElfError> {
    run_verified_binary_with_zkr(words, input_words, mode, false)
}
pub fn run_pure_qemu_meta_with_zkr(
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
        VerifiedRunOutput::Pure(o) => Ok(o),
        VerifiedRunOutput::Machine(_) => unreachable!(),
    }
}
pub fn run_pure_qemu_meta(
    words: &[u32],
    input_words: &[u64],
    meta_args: [u64; 5],
    out_words: usize,
    out_is_array: bool,
) -> Result<PureRunOutput, ElfError> {
    run_pure_qemu_meta_with_zkr(
        words,
        input_words,
        meta_args,
        out_words,
        out_is_array,
        false,
    )
}
pub fn run_pure_qemu_with_zkr(
    words: &[u32],
    xs: &[u64],
    extra: u64,
    allow_zkr: bool,
) -> Result<u64, ElfError> {
    Ok(run_pure_qemu_meta_with_zkr(
        words,
        xs,
        [xs.len() as u64, extra, 0, 0, 0],
        1,
        false,
        allow_zkr,
    )?
    .scalar)
}
pub fn run_pure_qemu(words: &[u32], xs: &[u64], extra: u64) -> Result<u64, ElfError> {
    run_pure_qemu_with_zkr(words, xs, extra, false)
}
pub fn run_machine_qemu_with_zkr(
    words: &[u32],
    state: &[u64],
    cmd: u64,
    args: [u64; 3],
    out_words: usize,
    max_effects: usize,
    allow_zkr: bool,
) -> Result<MachineRunOutput, ElfError> {
    match run_verified_binary_with_zkr(
        words,
        state,
        ElfMode::Machine {
            cmd,
            args,
            out_words,
            max_effects,
        },
        allow_zkr,
    )? {
        VerifiedRunOutput::Machine(o) => Ok(o),
        VerifiedRunOutput::Pure(_) => unreachable!(),
    }
}
pub fn run_machine_qemu(
    words: &[u32],
    state: &[u64],
    cmd: u64,
    args: [u64; 3],
    out_words: usize,
    max_effects: usize,
) -> Result<MachineRunOutput, ElfError> {
    run_machine_qemu_with_zkr(words, state, cmd, args, out_words, max_effects, false)
}
fn parse_effects(
    out: &[u8],
    off: usize,
    ec: u64,
    max_effects: usize,
) -> Result<Vec<EffectRecord>, ElfError> {
    if ec > max_effects as u64 {
        return Err(ElfError::EffectCountOverflow {
            returned: ec,
            max_effects,
        });
    }
    Ok((0..ec as usize)
        .map(|i| {
            let o = off + i * 32;
            EffectRecord {
                tag: read_u64_le(out, o),
                arg0: read_u64_le(out, o + 8),
                arg1: read_u64_le(out, o + 16),
                arg2: read_u64_le(out, o + 24),
            }
        })
        .collect())
}
pub fn run_pure_ext_entropy_qemu(
    words: &[u32],
    input_words: &[u64],
    meta_args: [u64; 5],
    entropy: &[u64],
    out_words: usize,
    out_is_array: bool,
) -> Result<PureRunOutput, ElfError> {
    let (elf, pfx, sfx) = build_static_elf64_framed_with_ext_ram(
        words,
        input_words,
        BuildMode::Pure {
            meta_args,
            out_words,
            out_is_array,
            bytes_out_cap: 0,
        },
        false,
        Some(entropy),
    )?;
    let raw = exec_raw_elf_in_seccomp_bwrap(
        &elf,
        select_qemu_cpu_flags(words, false),
        DEFAULT_QEMU_TIMEOUT,
    )?;
    let out = unwrap_framed(
        &raw,
        8 + if out_is_array { out_words * 8 } else { 0 },
        &pfx,
        &sfx,
    )?;
    let arr = if out_is_array {
        (0..out_words)
            .map(|i| read_u64_le(out, 8 + i * 8))
            .collect()
    } else {
        Vec::new()
    };
    Ok(PureRunOutput {
        scalar: read_u64_le(out, 0),
        out_words: arr,
    })
}
pub fn run_pure_ext_bytes_qemu(
    words: &[u32],
    input_words: &[u64],
    meta_args: [u64; 5],
    entropy: Option<&[u64]>,
    bytes_out_cap: usize,
) -> Result<PureBytesRunOutput, ElfError> {
    let (elf, pfx, sfx) = build_static_elf64_framed_with_ext_ram(
        words,
        input_words,
        BuildMode::Pure {
            meta_args,
            out_words: 0,
            out_is_array: false,
            bytes_out_cap,
        },
        false,
        entropy,
    )?;
    let raw = exec_raw_elf_in_seccomp_bwrap(
        &elf,
        select_qemu_cpu_flags(words, false),
        DEFAULT_QEMU_TIMEOUT,
    )?;
    let out = unwrap_framed(
        &raw,
        8 + if bytes_out_cap > 0 {
            8 + bytes_out_cap
        } else {
            0
        },
        &pfx,
        &sfx,
    )?;
    let out_bytes = if bytes_out_cap > 0 {
        let len = usize::try_from(read_u64_le(out, 8)).map_err(|_| ElfError::BadOutputLength {
            expected: bytes_out_cap,
            actual: usize::MAX,
        })?;
        if len > bytes_out_cap {
            return Err(ElfError::BadOutputLength {
                expected: bytes_out_cap,
                actual: len,
            });
        }
        out[16..16 + len].to_vec()
    } else {
        Vec::new()
    };
    Ok(PureBytesRunOutput {
        scalar: read_u64_le(out, 0),
        out_bytes,
    })
}
#[allow(clippy::too_many_arguments)]
pub fn run_ext_machine_qemu(
    words: &[u32],
    input_words: &[u64],
    cmd: u64,
    args: [u64; 3],
    public_out_words: usize,
    secret_state_words: usize,
    max_effects: usize,
    entropy: Option<&[u64]>,
    allow_zkr: bool,
) -> Result<ExtMachineRunOutput, ElfError> {
    let (elf, pfx, sfx) = build_static_elf64_framed_with_ext_ram(
        words,
        input_words,
        BuildMode::ExtMachine {
            cmd,
            args,
            public_out_words,
            secret_state_words,
            max_effects,
        },
        allow_zkr,
        entropy,
    )?;
    let raw = exec_raw_elf_in_seccomp_bwrap(
        &elf,
        select_qemu_cpu_flags(words, allow_zkr),
        DEFAULT_QEMU_TIMEOUT,
    )?;
    let (pb, sb) = (public_out_words * 8, secret_state_words * 8);
    let out = unwrap_framed(&raw, 24 + pb + sb + max_effects * 32, &pfx, &sfx)?;
    let (status, reply, ec) = (
        read_u64_le(out, 0),
        read_u64_le(out, 8),
        read_u64_le(out, 16),
    );
    let effects = parse_effects(out, 24 + pb + sb, ec, max_effects)?;
    Ok(ExtMachineRunOutput {
        status,
        reply,
        public_out: (0..public_out_words)
            .map(|i| read_u64_le(out, 24 + i * 8))
            .collect(),
        secret_state_bytes: out[24 + pb..24 + pb + sb].to_vec(),
        effects,
    })
}
pub fn run_compiler_qemu(words: &[u32], spec_wire: &[u64]) -> Result<CompilerRunOutput, ElfError> {
    let (elf, pfx, sfx) = build_static_elf64_framed_with_ext_ram(
        words,
        spec_wire,
        BuildMode::Machine {
            cmd: 0,
            args: [0, 0, 0],
            out_words: MAX_OUTPUT_WORDS,
            max_effects: 0,
        },
        false,
        None,
    )?;
    let raw = exec_raw_elf_in_seccomp_bwrap(
        &elf,
        select_qemu_cpu_flags(words, false),
        DEFAULT_QEMU_TIMEOUT,
    )?;
    let out = unwrap_framed(&raw, 24 + MAX_OUTPUT_WORDS * 8, &pfx, &sfx)?;
    Ok(CompilerRunOutput {
        status: read_u64_le(out, 0),
        out_len: read_u64_le(out, 8),
        out_words: (0..MAX_OUTPUT_WORDS)
            .map(|i| read_u64_le(out, 24 + i * 8))
            .collect(),
    })
}
