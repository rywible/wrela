//! Static and dynamic 4-axis RV64IM + Zbb + RVV 1.0 + RV64A/FENCE/FENCE.TSO/Zkr `CostVec`
//! measurement matching `Wrela.Isa.Rv64.instrCost` and `Wrela.Isa.Rv64.instrCostExt` across all
//! 89 instructions.
//!
//! Used by side-by-side spec comparison (`compare.rs`) to report exact per-step and cumulative
//! `(alu, mem, branch, mul_div)` cost vectors alongside real `qemu-riscv64` execution outputs.

use wrela_admit::elf::{
    CODE_BASE, EFFECT_BASE, ElfMode, HALT_ADDR, IN_BASE, INIT_SP, OUT_BASE, RAM_BASE, RAM_SIZE,
};
use wrela_spec::CostVec;

use crate::SplitMix64;

/// Default deterministic entropy seed for Zkr `SEED` (`csrrw rd, 0x015, x0`) during dynamic cost
/// measurement (`OPST = ES16 = 0b10` in bits `[31:30]`, 16-bit seeded entropy in bits `[15:0]`).
pub const DEFAULT_ZKR_ENTROPY_SEED: u64 = 0x5eed_0015_cafe_babe;

const FENCE_TSO_WORD: u32 = 0x8330_000f;
const SEED_OPST_ES16_BITS: u64 = 0x8000_0000;

const COST_ALU: CostVec = CostVec {
    alu: 1,
    mem: 0,
    branch: 0,
    mul_div: 0,
};
const COST_MEM: CostVec = CostVec {
    alu: 0,
    mem: 1,
    branch: 0,
    mul_div: 0,
};
const COST_BRANCH: CostVec = CostVec {
    alu: 0,
    mem: 0,
    branch: 1,
    mul_div: 0,
};
const COST_MUL_DIV: CostVec = CostVec {
    alu: 0,
    mem: 0,
    branch: 0,
    mul_div: 1,
};

/// Classifies a single 32-bit RISC-V instruction word into its exact 4-axis `CostVec` increment
/// matching `Wrela.Isa.Rv64.decode` + `decodeExt` + `instrCost` + `instrCostExt` across all
/// 89 instructions (62 base RV64IM + 5 Zbb + 10 integer RVV 1.0 + 12 RV64A/FENCE/FENCE.TSO/Zkr).
///
/// Returns `None` for any illegal or unrecognized instruction word (including illegal
/// `opcode == 0x3b, funct7 == 0x01, funct3 ∈ {1, 2, 3}`).
pub const fn classify_rv64_word_cost(word: u32) -> Option<CostVec> {
    let opcode = word & 0x7f;
    let rd = (word >> 7) & 0x1f;
    let funct3 = (word >> 12) & 0x7;
    let rs1 = (word >> 15) & 0x1f;
    let rs2 = (word >> 20) & 0x1f;
    let imm12 = (word >> 20) & 0xfff;
    let vm = (word >> 25) & 0x1;
    let funct6 = (word >> 26) & 0x3f;
    let funct7 = (word >> 25) & 0x7f;
    let funct5 = (word >> 27) & 0x1f;

    match opcode {
        // RV64I R-type ALU (10) + RV64M (8) + Zbb minu/maxu (2)
        0x33 => match funct7 {
            0x00 => Some(COST_ALU),
            0x20 if funct3 == 0x0 || funct3 == 0x5 => Some(COST_ALU),
            0x01 => Some(COST_MUL_DIV),
            0x05 if funct3 == 0x5 || funct3 == 0x7 => Some(COST_ALU),
            _ => None,
        },
        // RV64I I-type ALU (9) + Zbb clz/ctz/cpop (3)
        0x13 => match funct3 {
            0x0 | 0x2 | 0x3 | 0x4 | 0x6 | 0x7 => Some(COST_ALU),
            0x1 => {
                if funct6 == 0x00 || imm12 == 0x600 || imm12 == 0x601 || imm12 == 0x602 {
                    Some(COST_ALU)
                } else {
                    None
                }
            }
            0x5 if funct6 == 0x00 || funct6 == 0x10 => Some(COST_ALU),
            _ => None,
        },
        // RV64I W-type R-type ALU (5) + RV64M W-type (5); rejects f7=0x01, f3 in {1, 2, 3}!
        0x3b => match funct7 {
            0x00 if funct3 == 0x0 || funct3 == 0x1 || funct3 == 0x5 => Some(COST_ALU),
            0x20 if funct3 == 0x0 || funct3 == 0x5 => Some(COST_ALU),
            0x01 if funct3 == 0x0
                || funct3 == 0x4
                || funct3 == 0x5
                || funct3 == 0x6
                || funct3 == 0x7 =>
            {
                Some(COST_MUL_DIV)
            }
            _ => None,
        },
        // RV64I W-type I-type ALU (4)
        0x1b => match funct3 {
            0x0 => Some(COST_ALU),
            0x1 if funct7 == 0x00 => Some(COST_ALU),
            0x5 if funct7 == 0x00 || funct7 == 0x20 => Some(COST_ALU),
            _ => None,
        },
        // RV64I Upper immediates (2): LUI, AUIPC
        0x37 | 0x17 => Some(COST_ALU),
        // RV64I Loads (7): LB, LH, LW, LD, LBU, LHU, LWU
        0x03 if funct3 <= 0x6 => Some(COST_MEM),
        // RV64I Stores (4): SB, SH, SW, SD
        0x23 if funct3 <= 0x3 => Some(COST_MEM),
        // RV64I Branches (6): BEQ, BNE, BLT, BGE, BLTU, BGEU
        0x63 if funct3 != 0x2 && funct3 != 0x3 => Some(COST_BRANCH),
        // RV64I JAL (1)
        0x6f => Some(COST_BRANCH),
        // RV64I JALR (1)
        0x67 if funct3 == 0x0 => Some(COST_BRANCH),
        // RVV 1.0 unit-stride 64-bit load (`vle64`) and store (`vse64`) (2)
        0x07 | 0x27 if funct3 == 0x7 && rs2 == 0 && funct6 == 0 => Some(COST_MEM),
        // RVV 1.0 OP-V (8): vsetvli, vadd_vv, vsub_vv, vmul_vv, vredsum_vs, vmv_x_s, vmv_v_x, vmv_v_i
        0x57 => match funct3 {
            0x7 if ((word >> 31) & 0x1) == 0 => Some(COST_ALU),
            0x0 if funct6 == 0x00 || funct6 == 0x02 => Some(COST_ALU),
            0x2 => {
                if funct6 == 0x25 {
                    Some(COST_MUL_DIV)
                } else if funct6 == 0x00 || (funct6 == 0x10 && vm == 1 && rs1 == 0) {
                    Some(COST_ALU)
                } else {
                    None
                }
            }
            0x4 | 0x3 if funct6 == 0x17 && vm == 1 && rs2 == 0 => Some(COST_ALU),
            _ => None,
        },
        // RV64A 64-bit atomics (9): lr.d, sc.d, amoswap/add/and/or/xor/minu/maxu.d
        0x2f if funct3 == 0x3 => match funct5 {
            0x02 if rs2 == 0 => Some(COST_MEM),
            0x03 | 0x01 | 0x00 | 0x0c | 0x08 | 0x04 | 0x18 | 0x1c => Some(COST_MEM),
            _ => None,
        },
        // FENCE (`fm == 0`) and FENCE.TSO (`0x8330_000f`: `fm == 0x8, pred == 0x3, succ == 0x3`) (2)
        0x0f if (rd == 0 && funct3 == 0x0 && rs1 == 0 && ((word >> 28) & 0xf) == 0)
            || word == FENCE_TSO_WORD =>
        {
            Some(COST_MEM)
        }
        // Zkr SEED (`csrrw rd, 0x015, x0`) (1)
        0x73 if funct3 == 0x1 && rs1 == 0 && imm12 == 0x015 => Some(COST_ALU),
        _ => None,
    }
}

/// Sums the 4-axis `CostVec` across all static instruction words in a binary, returning `None`
/// if any instruction word is illegal or unrecognized.
pub fn try_static_rv64_cost(words: &[u32]) -> Option<CostVec> {
    let mut total = CostVec::default();
    for &w in words {
        total = add_cost(total, classify_rv64_word_cost(w)?);
    }
    Some(total)
}

/// Sums the 4-axis `CostVec` across all valid static instruction words in a binary.
/// Unrecognized/illegal words contribute zero (never misclassified as ALU).
pub fn static_rv64_cost(words: &[u32]) -> CostVec {
    let mut total = CostVec::default();
    for &w in words {
        if let Some(c) = classify_rv64_word_cost(w) {
            total = add_cost(total, c);
        }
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
    if len == 0 || !addr.is_multiple_of(len as u64) {
        return None;
    }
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

/// Returns `true` iff `vtypei` selects `SEW = 64, LMUL = 1` with zero reserved bits `[10:8]`
/// and any architectural `(vta, vma)` policy (`0x018` tu/mu, `0x058` ta/mu, `0x098` tu/ma,
/// `0x0d8` ta/ma).
pub const fn is_valid_vtype_e64_m1(vtypei: u32) -> bool {
    let vlmul = vtypei & 0x7;
    let vsew = (vtypei >> 3) & 0x7;
    let _vta = (vtypei >> 6) & 0x1;
    let _vma = (vtypei >> 7) & 0x1;
    let reserved = (vtypei >> 8) & 0x7;
    vlmul == 0 && vsew == 3 && reserved == 0
}

const fn is_configured_e64_m1(vill: bool, vtype: u32, vl: usize) -> bool {
    !vill && is_valid_vtype_e64_m1(vtype) && vl <= 2
}

const fn rvv_lane_active(vl: usize, v0_lo: u64, vm: bool, lane: usize) -> bool {
    lane < vl && (vm || (((v0_lo >> lane) & 1) == 1))
}

/// Formats a deterministic Zkr `SEED` CSR (`0x015`) word with `OPST = ES16` (`bits [31:30] = 0b10`)
/// and 16 bits of conditioned entropy in `bits [15:0]`, matching `Wrela.Isa.Rv64.formatSeedWord`.
pub const fn format_zkr_seed_es16(raw: u64) -> u64 {
    SEED_OPST_ES16_BITS | (raw & 0xffff)
}

/// Measures the exact dynamic 4-axis `CostVec` of executing a verified RV64IM + Zbb +
/// integer RVV 1.0 (`VLEN=128, SEW=64, LMUL=1`, `vta`/`vma` supported) +
/// RV64A/FENCE/FENCE.TSO/Zkr binary under the Wrela flat-memory ABI (`Pure` or `Machine`).
///
/// Uses `DEFAULT_ZKR_ENTROPY_SEED` for deterministic Zkr `SEED` execution. Enforces natural
/// alignment (`addr.is_multiple_of(len as u64)`), RAM bounds, RISC-V A §8.3 `lrReservation`
/// invalidation, and RVV 1.0 §6.1 `vill` non-trapping `vsetvli` semantics matching
/// `Wrela.Isa.Rv64`. Returns `None` cleanly if the binary traps or exceeds `max_steps`.
pub fn measure_rv64im_dynamic_cost(
    words: &[u32],
    input_words: &[u64],
    mode: ElfMode,
    max_steps: usize,
) -> Option<CostVec> {
    measure_rv64im_dynamic_cost_seeded(
        words,
        input_words,
        mode,
        max_steps,
        DEFAULT_ZKR_ENTROPY_SEED,
    )
}

/// Measures the exact dynamic 4-axis `CostVec` with an explicit deterministic `entropy_seed`
/// for Zkr `SEED` (`csrrw rd, 0x015, x0`) instructions.
pub fn measure_rv64im_dynamic_cost_seeded(
    words: &[u32],
    input_words: &[u64],
    mode: ElfMode,
    max_steps: usize,
    entropy_seed: u64,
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

    let mut vregs = [(0u64, 0u64); 32];
    let mut vl: usize = 0;
    let mut vtype: u32 = 0;
    let mut vill: bool = true;
    let mut lr_reservation: Option<u64> = None;
    let mut entropy_rng = SplitMix64::new(entropy_seed);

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
        let step_cost = classify_rv64_word_cost(word)?;

        let opcode = word & 0x7f;
        let rd = ((word >> 7) & 0x1f) as usize;
        let funct3 = (word >> 12) & 0x7;
        let rs1 = ((word >> 15) & 0x1f) as usize;
        let rs2 = ((word >> 20) & 0x1f) as usize;
        let imm12 = (word >> 20) & 0xfff;
        let vm = ((word >> 25) & 0x1) == 1;
        let funct6 = (word >> 26) & 0x3f;
        let funct7 = (word >> 25) & 0x7f;
        let funct5 = (word >> 27) & 0x1f;

        let v1 = regs[rs1];
        let v2 = regs[rs2];
        let mut next_pc = pc.wrapping_add(4);

        match opcode {
            0x37 => {
                // LUI (base RV64I ALU: preserves lr_reservation)
                regs[rd] = imm_u(word) as u64;
            }
            0x17 => {
                // AUIPC (base RV64I ALU: preserves lr_reservation)
                regs[rd] = pc.wrapping_add(imm_u(word) as u64);
            }
            0x6f => {
                // JAL (clears lr_reservation per RISC-V A §8.3)
                let target = pc.wrapping_add(imm_j(word) as u64);
                if !target.is_multiple_of(4) {
                    return None;
                }
                regs[rd] = next_pc;
                next_pc = target;
                lr_reservation = None;
            }
            0x67 if funct3 == 0 => {
                // JALR (clears lr_reservation per RISC-V A §8.3)
                let target = v1.wrapping_add(imm_i(word) as u64) & !1u64;
                if !target.is_multiple_of(4) {
                    return None;
                }
                regs[rd] = next_pc;
                next_pc = target;
                lr_reservation = None;
            }
            0x63 => {
                // ALL conditional branches clear lr_reservation (taken or not-taken) per RISC-V A §8.3.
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
                    let target = pc.wrapping_add(imm_b(word) as u64);
                    if !target.is_multiple_of(4) {
                        return None;
                    }
                    next_pc = target;
                }
                lr_reservation = None;
            }
            0x03 => {
                // ALL base loads clear lr_reservation per RISC-V A §8.3.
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
                lr_reservation = None;
            }
            0x23 => {
                // ALL base stores clear lr_reservation per RISC-V A §8.3.
                let addr = v1.wrapping_add(imm_s(word) as u64);
                let len = match funct3 {
                    0x0 => 1,
                    0x1 => 2,
                    0x2 => 4,
                    0x3 => 8,
                    _ => return None,
                };
                store_bytes(&mut ram, addr, len, v2)?;
                lr_reservation = None;
            }
            0x13 => {
                let imm = imm_i(word);
                let shamt = (word >> 20) & 0x3f;
                let mut is_zbb = false;
                let res = match funct3 {
                    0x0 => v1.wrapping_add(imm as u64),
                    0x2 => u64::from((v1 as i64) < imm),
                    0x3 => u64::from(v1 < (imm as u64)),
                    0x4 => v1 ^ (imm as u64),
                    0x6 => v1 | (imm as u64),
                    0x7 => v1 & (imm as u64),
                    0x1 if funct6 == 0x00 => v1.wrapping_shl(shamt),
                    // Zbb: clz, ctz, cpop (non-base-I: clear lr_reservation per RISC-V A §8.3)
                    0x1 if imm12 == 0x600 => {
                        is_zbb = true;
                        u64::from(v1.leading_zeros())
                    }
                    0x1 if imm12 == 0x601 => {
                        is_zbb = true;
                        u64::from(v1.trailing_zeros())
                    }
                    0x1 if imm12 == 0x602 => {
                        is_zbb = true;
                        u64::from(v1.count_ones())
                    }
                    0x5 if funct6 == 0x00 => v1.wrapping_shr(shamt),
                    0x5 if funct6 == 0x10 => ((v1 as i64).wrapping_shr(shamt)) as u64,
                    _ => return None,
                };
                regs[rd] = res;
                if is_zbb {
                    lr_reservation = None;
                }
            }
            0x1b => {
                // Base RV64I W-type I-ALU (preserves lr_reservation)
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
                let clears_lr = funct7 == 0x01 || funct7 == 0x05;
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
                    // Zbb: minu, maxu (clear lr_reservation)
                    (0x05, 0x5) => v1.min(v2),
                    (0x05, 0x7) => v1.max(v2),
                    // RV64M: MUL/DIV/REM (clear lr_reservation per RISC-V A §8.3)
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
                if clears_lr {
                    lr_reservation = None;
                }
            }
            0x3b => {
                let clears_lr = funct7 == 0x01;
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
                    // RV64M W-type: MULW/DIVW/DIVUW/REMW/REMUW (clear lr_reservation per RISC-V A §8.3)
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
                if clears_lr {
                    lr_reservation = None;
                }
            }
            // RVV 1.0 unit-stride 64-bit load (`vle64.v`) (clears lr_reservation)
            0x07 if funct3 == 0x7 && rs2 == 0 && funct6 == 0 => {
                if !is_configured_e64_m1(vill, vtype, vl) || (!vm && rd == 0) {
                    return None;
                }
                let act0 = rvv_lane_active(vl, vregs[0].0, vm, 0);
                let act1 = rvv_lane_active(vl, vregs[0].0, vm, 1);
                let addr0 = v1;
                let addr1 = v1.wrapping_add(8);
                let old = vregs[rd];
                let l0 = if act0 {
                    load_bytes(&ram, addr0, 8)?
                } else {
                    old.0
                };
                let l1 = if act1 {
                    load_bytes(&ram, addr1, 8)?
                } else {
                    old.1
                };
                vregs[rd] = (l0, l1);
                lr_reservation = None;
            }
            // RVV 1.0 unit-stride 64-bit store (`vse64.v`) (clears lr_reservation)
            0x27 if funct3 == 0x7 && rs2 == 0 && funct6 == 0 => {
                if !is_configured_e64_m1(vill, vtype, vl) {
                    return None;
                }
                let act0 = rvv_lane_active(vl, vregs[0].0, vm, 0);
                let act1 = rvv_lane_active(vl, vregs[0].0, vm, 1);
                let addr0 = v1;
                let addr1 = v1.wrapping_add(8);
                if (act0 && ram_offset(addr0, 8).is_none())
                    || (act1 && ram_offset(addr1, 8).is_none())
                {
                    return None;
                }
                let src = vregs[rd];
                if act0 {
                    store_bytes(&mut ram, addr0, 8, src.0)?;
                }
                if act1 {
                    store_bytes(&mut ram, addr1, 8, src.1)?;
                }
                lr_reservation = None;
            }
            // RVV 1.0 OP-V: vsetvli, vadd.vv, vsub.vv, vmul.vv, vredsum.vs, vmv.x.s, vmv.v.x, vmv.v.i
            // All RVV instructions clear lr_reservation per RISC-V A §8.3.
            0x57 => {
                match funct3 {
                    0x7 if ((word >> 31) & 0x1) == 0 => {
                        let vtypei = (word >> 20) & 0x7ff;
                        // Per RVV 1.0 §6.1 & `Wrela.Isa.Rv64.execExt`: unsupported `vtypei`
                        // (or `vsetvli x0, x0, vtypei` while unconfigured) does NOT trap — it
                        // sets `vill = true, vtype = 0, vl = 0, rd = 0` and advances PC.
                        if !is_valid_vtype_e64_m1(vtypei) {
                            regs[rd] = 0;
                            vtype = 0;
                            vl = 0;
                            vill = true;
                        } else if rs1 != 0 {
                            let new_vl = v1.min(2) as usize;
                            regs[rd] = new_vl as u64;
                            vtype = vtypei;
                            vl = new_vl;
                            vill = false;
                        } else if rd != 0 {
                            regs[rd] = 2;
                            vtype = vtypei;
                            vl = 2;
                            vill = false;
                        } else if is_configured_e64_m1(vill, vtype, vl) {
                            regs[rd] = vl as u64;
                            vtype = vtypei;
                            vill = false;
                        } else {
                            regs[rd] = 0;
                            vtype = 0;
                            vl = 0;
                            vill = true;
                        }
                    }
                    0x0 if funct6 == 0x00 || funct6 == 0x02 => {
                        if !is_configured_e64_m1(vill, vtype, vl) || (!vm && rd == 0) {
                            return None;
                        }
                        let act0 = rvv_lane_active(vl, vregs[0].0, vm, 0);
                        let act1 = rvv_lane_active(vl, vregs[0].0, vm, 1);
                        let a = vregs[rs2];
                        let b = vregs[rs1];
                        let old = vregs[rd];
                        let (l0, l1) = if funct6 == 0x00 {
                            (
                                if act0 { a.0.wrapping_add(b.0) } else { old.0 },
                                if act1 { a.1.wrapping_add(b.1) } else { old.1 },
                            )
                        } else {
                            (
                                if act0 { a.0.wrapping_sub(b.0) } else { old.0 },
                                if act1 { a.1.wrapping_sub(b.1) } else { old.1 },
                            )
                        };
                        vregs[rd] = (l0, l1);
                    }
                    0x2 if funct6 == 0x25 => {
                        if !is_configured_e64_m1(vill, vtype, vl) || (!vm && rd == 0) {
                            return None;
                        }
                        let act0 = rvv_lane_active(vl, vregs[0].0, vm, 0);
                        let act1 = rvv_lane_active(vl, vregs[0].0, vm, 1);
                        let a = vregs[rs2];
                        let b = vregs[rs1];
                        let old = vregs[rd];
                        let l0 = if act0 { a.0.wrapping_mul(b.0) } else { old.0 };
                        let l1 = if act1 { a.1.wrapping_mul(b.1) } else { old.1 };
                        vregs[rd] = (l0, l1);
                    }
                    0x2 if funct6 == 0x00 => {
                        if !is_configured_e64_m1(vill, vtype, vl) {
                            return None;
                        }
                        if vl > 0 {
                            let init = vregs[rs1].0;
                            let src = vregs[rs2];
                            let add0 = if rvv_lane_active(vl, vregs[0].0, vm, 0) {
                                src.0
                            } else {
                                0
                            };
                            let add1 = if rvv_lane_active(vl, vregs[0].0, vm, 1) {
                                src.1
                            } else {
                                0
                            };
                            vregs[rd].0 = init.wrapping_add(add0).wrapping_add(add1);
                        }
                    }
                    0x2 if funct6 == 0x10 && vm && rs1 == 0 => {
                        if !is_configured_e64_m1(vill, vtype, vl) {
                            return None;
                        }
                        regs[rd] = vregs[rs2].0;
                    }
                    0x4 if funct6 == 0x17 && vm && rs2 == 0 => {
                        if !is_configured_e64_m1(vill, vtype, vl) {
                            return None;
                        }
                        let old = vregs[rd];
                        vregs[rd] = (
                            if 0 < vl { v1 } else { old.0 },
                            if 1 < vl { v1 } else { old.1 },
                        );
                    }
                    0x3 if funct6 == 0x17 && vm && rs2 == 0 => {
                        if !is_configured_e64_m1(vill, vtype, vl) {
                            return None;
                        }
                        let val = sign_extend(rs1 as u64, 5) as u64;
                        let old = vregs[rd];
                        vregs[rd] = (
                            if 0 < vl { val } else { old.0 },
                            if 1 < vl { val } else { old.1 },
                        );
                    }
                    _ => return None,
                }
                lr_reservation = None;
            }
            // RV64A 64-bit atomics: lr.d, sc.d, amoswap/add/and/or/xor/minu/maxu.d
            0x2f if funct3 == 0x3 => {
                let addr = v1;
                match funct5 {
                    0x02 if rs2 == 0 => {
                        let val = load_bytes(&ram, addr, 8)?;
                        regs[rd] = val;
                        lr_reservation = Some(addr);
                    }
                    0x03 => {
                        // Must validate aligned address even when reservation misses (`Rv64.lean`).
                        let _ = ram_offset(addr, 8)?;
                        if lr_reservation == Some(addr) {
                            store_bytes(&mut ram, addr, 8, v2)?;
                            regs[rd] = 0;
                        } else {
                            regs[rd] = 1;
                        }
                        lr_reservation = None;
                    }
                    0x01 | 0x00 | 0x0c | 0x08 | 0x04 | 0x18 | 0x1c => {
                        let old = load_bytes(&ram, addr, 8)?;
                        let next_val = match funct5 {
                            0x01 => v2,
                            0x00 => old.wrapping_add(v2),
                            0x0c => old & v2,
                            0x08 => old | v2,
                            0x04 => old ^ v2,
                            0x18 => old.min(v2),
                            0x1c => old.max(v2),
                            _ => unreachable!(),
                        };
                        store_bytes(&mut ram, addr, 8, next_val)?;
                        regs[rd] = old;
                        lr_reservation = None;
                    }
                    _ => return None,
                }
            }
            // FENCE & FENCE.TSO (clear lr_reservation per `Wrela.Isa.Rv64.execExt` & A §8.3)
            0x0f if (rd == 0 && funct3 == 0x0 && rs1 == 0 && ((word >> 28) & 0xf) == 0)
                || word == FENCE_TSO_WORD =>
            {
                lr_reservation = None;
            }
            // Zkr SEED (`csrrw rd, 0x015, x0`):
            // Per RISC-V Zicsr §9.1 & `Wrela.Isa.Rv64.execExt`: when `rd == 0`, CSR read
            // side-effects are suppressed (entropy stream does NOT advance); reservation is
            // always cleared per RISC-V A §8.3.
            0x73 if funct3 == 0x1 && rs1 == 0 && imm12 == 0x015 => {
                if rd != 0 {
                    let raw = entropy_rng.next_u64();
                    regs[rd] = format_zkr_seed_es16(raw);
                }
                lr_reservation = None;
            }
            _ => return None,
        }

        regs[0] = 0;
        cost = add_cost(cost, step_cost);
        pc = next_pc;
    }

    None
}
