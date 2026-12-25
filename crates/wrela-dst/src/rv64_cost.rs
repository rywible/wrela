//! Static and dynamic 4-axis RV64IM `CostVec` measurement matching `Wrela.Isa.Rv64.instrCost`.
//!
//! Used by side-by-side spec comparison (`compare.rs`) to report exact per-step and cumulative
//! `(alu, mem, branch, mul_div)` cost vectors alongside real `qemu-riscv64` execution outputs.

use wrela_gate::elf::{
    CODE_BASE, EFFECT_BASE, ElfMode, HALT_ADDR, IN_BASE, INIT_SP, OUT_BASE, RAM_BASE, RAM_SIZE,
};
use wrela_spec::CostVec;

/// Classifies a single 32-bit RV64IM instruction word into its 4-axis `CostVec` increment
/// matching `Wrela.Isa.Rv64.instrCost`:
/// - `mem`: LOAD (`0x03`), STORE (`0x23`)
/// - `branch`: BRANCH (`0x63`), JAL (`0x6f`), JALR (`0x67`)
/// - `mul_div`: OP (`0x33`) or OP-32 (`0x3b`) with `funct7 == 0x01`
/// - `alu`: all other integer/immediate/upper/extension arithmetic ops
pub const fn classify_rv64_word_cost(word: u32) -> CostVec {
    let opcode = word & 0x7f;
    let funct7 = (word >> 25) & 0x7f;
    match opcode {
        0x03 | 0x23 => CostVec {
            alu: 0,
            mem: 1,
            branch: 0,
            mul_div: 0,
        },
        0x63 | 0x67 | 0x6f => CostVec {
            alu: 0,
            mem: 0,
            branch: 1,
            mul_div: 0,
        },
        0x33 | 0x3b if funct7 == 0x01 => CostVec {
            alu: 0,
            mem: 0,
            branch: 0,
            mul_div: 1,
        },
        _ => CostVec {
            alu: 1,
            mem: 0,
            branch: 0,
            mul_div: 0,
        },
    }
}

/// Sums the 4-axis `CostVec` across all static instruction words in a binary.
pub fn static_rv64_cost(words: &[u32]) -> CostVec {
    let mut total = CostVec::default();
    for &w in words {
        total = add_cost(total, classify_rv64_word_cost(w));
    }
    total
}

/// Componentwise saturating addition of two `CostVec`s.
pub const fn add_cost(a: CostVec, b: CostVec) -> CostVec {
    CostVec {
        alu: a.alu.saturating_add(b.alu),
        mem: a.mem.saturating_add(b.mem),
        branch: a.branch.saturating_add(b.branch),
        mul_div: a.mul_div.saturating_add(b.mul_div),
    }
}

const fn sign_extend(val: u64, bits: u32) -> i64 {
    let shift = 64 - bits;
    ((val << shift) as i64) >> shift
}

const fn imm_i(word: u32) -> i64 {
    sign_extend((word >> 20) as u64, 12)
}

const fn imm_s(word: u32) -> i64 {
    let lo = ((word >> 7) & 0x1f) as u64;
    let hi = ((word >> 25) & 0x7f) as u64;
    sign_extend((hi << 5) | lo, 12)
}

const fn imm_b(word: u32) -> i64 {
    let b11 = ((word >> 7) & 1) as u64;
    let b4_1 = ((word >> 8) & 0xf) as u64;
    let b10_5 = ((word >> 25) & 0x3f) as u64;
    let b12 = ((word >> 31) & 1) as u64;
    sign_extend((b12 << 12) | (b11 << 11) | (b10_5 << 5) | (b4_1 << 1), 13)
}

const fn imm_u(word: u32) -> i64 {
    ((word & 0xffff_f000) as i32) as i64
}

const fn imm_j(word: u32) -> i64 {
    let b19_12 = ((word >> 12) & 0xff) as u64;
    let b11 = ((word >> 20) & 1) as u64;
    let b10_1 = ((word >> 21) & 0x3ff) as u64;
    let b20 = ((word >> 31) & 1) as u64;
    sign_extend((b20 << 20) | (b19_12 << 12) | (b11 << 11) | (b10_1 << 1), 21)
}

fn ram_offset(addr: u64, len: usize) -> Option<usize> {
    let rel = addr.checked_sub(RAM_BASE)?;
    let end = rel.checked_add(len as u64)?;
    if end <= RAM_SIZE {
        Some(rel as usize)
    } else {
        None
    }
}

fn load_bytes(ram: &[u8], addr: u64, len: usize) -> Option<u64> {
    let off = ram_offset(addr, len)?;
    let mut buf = [0u8; 8];
    buf[..len].copy_from_slice(&ram[off..off + len]);
    Some(u64::from_le_bytes(buf))
}

fn store_bytes(ram: &mut [u8], addr: u64, len: usize, val: u64) -> Option<()> {
    let off = ram_offset(addr, len)?;
    let bytes = val.to_le_bytes();
    ram[off..off + len].copy_from_slice(&bytes[..len]);
    Some(())
}

/// Measures the exact dynamic 4-axis `CostVec` of executing a verified RV64IM binary
/// under the Wrela flat-memory ABI (`Pure` or `Machine`).
///
/// Returns `None` cleanly if the binary uses an extended/unrecognized instruction (e.g., Zbb/RVV),
/// traps, or exceeds `max_steps`, allowing callers to fall back to receipt/static `CostVec`
/// while real outputs remain authoritative from `qemu-riscv64`.
pub fn measure_rv64im_dynamic_cost(
    words: &[u32],
    input_words: &[u64],
    mode: ElfMode,
    max_steps: usize,
) -> Option<CostVec> {
    let mut ram = vec![0u8; RAM_SIZE as usize];
    for (idx, &w) in input_words.iter().enumerate() {
        let addr = IN_BASE.checked_add((idx as u64).checked_mul(8)?)?;
        store_bytes(&mut ram, addr, 8, w)?;
    }

    let mut regs = [0u64; 32];
    regs[1] = HALT_ADDR;
    regs[2] = INIT_SP;
    regs[10] = IN_BASE;
    match mode {
        ElfMode::Pure { meta_args, .. } => {
            regs[11] = meta_args[0];
            regs[12] = meta_args[1];
            regs[13] = meta_args[2];
            regs[14] = meta_args[3];
            regs[15] = meta_args[4];
            regs[16] = OUT_BASE;
            regs[17] = 0;
        }
        ElfMode::Machine { cmd, args, .. } => {
            regs[11] = input_words.len() as u64;
            regs[12] = cmd;
            regs[13] = args[0];
            regs[14] = args[1];
            regs[15] = args[2];
            regs[16] = OUT_BASE;
            regs[17] = EFFECT_BASE;
        }
    }

    let mut pc = CODE_BASE;
    let mut cost = CostVec::default();

    for _ in 0..max_steps {
        if pc == HALT_ADDR {
            return Some(cost);
        }
        if pc < CODE_BASE || !pc.is_multiple_of(4) {
            return None;
        }
        let idx = ((pc - CODE_BASE) / 4) as usize;
        let word = *words.get(idx)?;

        let opcode = word & 0x7f;
        let rd = ((word >> 7) & 0x1f) as usize;
        let funct3 = (word >> 12) & 0x7;
        let rs1 = ((word >> 15) & 0x1f) as usize;
        let rs2 = ((word >> 20) & 0x1f) as usize;
        let funct7 = (word >> 25) & 0x7f;

        let v1 = regs[rs1];
        let v2 = regs[rs2];
        let mut next_pc = pc.wrapping_add(4);

        match opcode {
            0x37 => {
                // LUI
                regs[rd] = imm_u(word) as u64;
            }
            0x17 => {
                // AUIPC
                regs[rd] = pc.wrapping_add(imm_u(word) as u64);
            }
            0x6f => {
                // JAL
                regs[rd] = next_pc;
                next_pc = pc.wrapping_add(imm_j(word) as u64);
            }
            0x67 if funct3 == 0 => {
                // JALR
                let target = v1.wrapping_add(imm_i(word) as u64) & !1u64;
                regs[rd] = next_pc;
                next_pc = target;
            }
            0x63 => {
                let taken = match funct3 {
                    0x0 => v1 == v2,
                    0x1 => v1 != v2,
                    0x4 => (v1 as i64) < (v2 as i64),
                    0x5 => (v1 as i64) >= (v2 as i64),
                    0x6 => v1 < v2,
                    0x7 => v1 >= v2,
                    _ => return None,
                };
                if taken {
                    next_pc = pc.wrapping_add(imm_b(word) as u64);
                }
            }
            0x03 => {
                let addr = v1.wrapping_add(imm_i(word) as u64);
                let val = match funct3 {
                    0x0 => sign_extend(load_bytes(&ram, addr, 1)?, 8) as u64,
                    0x1 => sign_extend(load_bytes(&ram, addr, 2)?, 16) as u64,
                    0x2 => sign_extend(load_bytes(&ram, addr, 4)?, 32) as u64,
                    0x3 => load_bytes(&ram, addr, 8)?,
                    0x4 => load_bytes(&ram, addr, 1)?,
                    0x5 => load_bytes(&ram, addr, 2)?,
                    0x6 => load_bytes(&ram, addr, 4)?,
                    _ => return None,
                };
                regs[rd] = val;
            }
            0x23 => {
                let addr = v1.wrapping_add(imm_s(word) as u64);
                let len = match funct3 {
                    0x0 => 1,
                    0x1 => 2,
                    0x2 => 4,
                    0x3 => 8,
                    _ => return None,
                };
                store_bytes(&mut ram, addr, len, v2)?;
            }
            0x13 => {
                let imm = imm_i(word);
                let shamt = (word >> 20) & 0x3f;
                let funct6 = (word >> 26) & 0x3f;
                let res = match funct3 {
                    0x0 => v1.wrapping_add(imm as u64),
                    0x2 => u64::from((v1 as i64) < imm),
                    0x3 => u64::from(v1 < (imm as u64)),
                    0x4 => v1 ^ (imm as u64),
                    0x6 => v1 | (imm as u64),
                    0x7 => v1 & (imm as u64),
                    0x1 if funct6 == 0x00 => v1.wrapping_shl(shamt),
                    0x5 if funct6 == 0x00 => v1.wrapping_shr(shamt),
                    0x5 if funct6 == 0x10 => ((v1 as i64).wrapping_shr(shamt)) as u64,
                    _ => return None,
                };
                regs[rd] = res;
            }
            0x1b => {
                let imm = imm_i(word) as i32;
                let shamt = (word >> 20) & 0x1f;
                let res32: i32 = match funct3 {
                    0x0 => (v1 as i32).wrapping_add(imm),
                    0x1 if funct7 == 0x00 => ((v1 as u32).wrapping_shl(shamt)) as i32,
                    0x5 if funct7 == 0x00 => ((v1 as u32).wrapping_shr(shamt)) as i32,
                    0x5 if funct7 == 0x20 => (v1 as i32).wrapping_shr(shamt),
                    _ => return None,
                };
                regs[rd] = (res32 as i64) as u64;
            }
            0x33 => {
                let res = match (funct7, funct3) {
                    (0x00, 0x0) => v1.wrapping_add(v2),
                    (0x20, 0x0) => v1.wrapping_sub(v2),
                    (0x00, 0x1) => v1.wrapping_shl((v2 & 0x3f) as u32),
                    (0x00, 0x2) => u64::from((v1 as i64) < (v2 as i64)),
                    (0x00, 0x3) => u64::from(v1 < v2),
                    (0x00, 0x4) => v1 ^ v2,
                    (0x00, 0x5) => v1.wrapping_shr((v2 & 0x3f) as u32),
                    (0x20, 0x5) => ((v1 as i64).wrapping_shr((v2 & 0x3f) as u32)) as u64,
                    (0x00, 0x6) => v1 | v2,
                    (0x00, 0x7) => v1 & v2,
                    (0x01, 0x0) => v1.wrapping_mul(v2),
                    (0x01, 0x1) => {
                        ((((v1 as i64) as i128).wrapping_mul((v2 as i64) as i128)) >> 64) as u64
                    }
                    (0x01, 0x2) => {
                        ((((v1 as i64) as i128).wrapping_mul(v2 as i128)) >> 64) as u64
                    }
                    (0x01, 0x3) => (((v1 as u128).wrapping_mul(v2 as u128)) >> 64) as u64,
                    (0x01, 0x4) => {
                        let a = v1 as i64;
                        let b = v2 as i64;
                        if b == 0 {
                            u64::MAX
                        } else if a == i64::MIN && b == -1 {
                            a as u64
                        } else {
                            (a / b) as u64
                        }
                    }
                    (0x01, 0x5) => v1.checked_div(v2).unwrap_or(u64::MAX),
                    (0x01, 0x6) => {
                        let a = v1 as i64;
                        let b = v2 as i64;
                        if b == 0 {
                            v1
                        } else if a == i64::MIN && b == -1 {
                            0
                        } else {
                            (a % b) as u64
                        }
                    }
                    (0x01, 0x7) => v1.checked_rem(v2).unwrap_or(v1),
                    _ => return None,
                };
                regs[rd] = res;
            }
            0x3b => {
                let a32 = v1 as i32;
                let b32 = v2 as i32;
                let u1 = v1 as u32;
                let u2 = v2 as u32;
                let res32: i32 = match (funct7, funct3) {
                    (0x00, 0x0) => a32.wrapping_add(b32),
                    (0x20, 0x0) => a32.wrapping_sub(b32),
                    (0x00, 0x1) => u1.wrapping_shl(u2 & 0x1f) as i32,
                    (0x00, 0x5) => u1.wrapping_shr(u2 & 0x1f) as i32,
                    (0x20, 0x5) => a32.wrapping_shr(u2 & 0x1f),
                    (0x01, 0x0) => a32.wrapping_mul(b32),
                    (0x01, 0x4) => {
                        if b32 == 0 {
                            -1
                        } else if a32 == i32::MIN && b32 == -1 {
                            a32
                        } else {
                            a32 / b32
                        }
                    }
                    (0x01, 0x5) => u1.checked_div(u2).map_or(-1, |q| q as i32),
                    (0x01, 0x6) => {
                        if b32 == 0 {
                            a32
                        } else if a32 == i32::MIN && b32 == -1 {
                            0
                        } else {
                            a32 % b32
                        }
                    }
                    (0x01, 0x7) => u1.checked_rem(u2).map_or(a32, |r| r as i32),
                    _ => return None,
                };
                regs[rd] = (res32 as i64) as u64;
            }
            _ => return None,
        }

        regs[0] = 0;
        cost = add_cost(cost, classify_rv64_word_cost(word));
        pc = next_pc;
    }

    None
}
