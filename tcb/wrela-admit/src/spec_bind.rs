//! Tier 0A Canonical Spec-to-Challenge Binding (`spec_bind.rs`).
//! Private to `wrela-admit` (`main.rs` only, never in `lib.rs`). Strictly binds verified
//! `canon_roundtrip.rs` canonical ASTs and authored elaboration inputs to `Challenge.ndjson`.
//!
//! Supports Lean 4's `expandListLit` `ExprKind::Let` + `ExprKind::Bvar` splitting and
//! `List.append` in strict bounded time with an explicit work stack.

use crate::comparator::inspect::{
    ExprKind, ParsedExportGraph, expr_is_const, expr_spine, unwrap_mdata,
};
const CANON_PFX: &str = "WrelaCore.Core.Canonical.";
const MAX_LIST_DECODE: usize = 262_144;
const MAX_LET_STEPS: usize = 4_096;
const MAX_LET_ARENA_ENTRIES: usize = 65_536;
const MAX_NAT_STEPS: usize = 4_096;

/// Persistent parent-pointer environment for O(1) `ExprKind::Let` / `ExprKind::Bvar`
/// resolution across Lean 4's `expandListLit` (>= 32-element list literal splitting).
struct LetArena {
    /// Each entry `(val_eid, val_ctx, parent_ctx)`; `ctx == 0` is the empty environment.
    entries: Vec<(u64, usize, usize)>,
    steps: usize,
    max_steps: usize,
}

impl Default for LetArena {
    fn default() -> Self {
        Self::with_budget(MAX_LET_ARENA_ENTRIES.saturating_mul(64))
    }
}

impl LetArena {
    fn with_budget(max_steps: usize) -> Self {
        Self {
            entries: Vec::new(),
            steps: 0,
            max_steps,
        }
    }

    fn bump_step(&mut self) -> Result<(), String> {
        self.steps = self.steps.saturating_add(1);
        if self.steps > self.max_steps {
            return Err(format!(
                "Challenge export term decode step budget exceeded ({})",
                self.max_steps
            ));
        }
        Ok(())
    }

    fn push(&mut self, val_eid: u64, ctx: usize) -> Result<usize, String> {
        if self.entries.len() >= MAX_LET_ARENA_ENTRIES {
            return Err(format!(
                "LetArena entry limit exceeded ({MAX_LET_ARENA_ENTRIES})"
            ));
        }
        self.entries.push((val_eid, ctx, ctx));
        Ok(self.entries.len())
    }

    fn lookup_bvar(&mut self, mut ctx: usize, mut idx: u64) -> Result<(u64, usize), String> {
        let mut hops = 0usize;
        while ctx > 0 {
            self.bump_step()?;
            hops += 1;
            if hops > MAX_LET_STEPS {
                return Err("Bvar lookup depth limit exceeded".into());
            }
            let (val_eid, val_ctx, parent) = self.entries[ctx - 1];
            if idx == 0 {
                return Ok((val_eid, val_ctx));
            }
            idx -= 1;
            ctx = parent;
        }
        Err("unbound Bvar in Challenge export term".into())
    }

    fn resolve(
        &mut self,
        g: &ParsedExportGraph,
        mut eid: u64,
        mut ctx: usize,
    ) -> Result<(u64, usize), String> {
        for _ in 0..MAX_LET_STEPS {
            self.bump_step()?;
            eid = unwrap_mdata(g, eid).ok_or("bad mdata")?;
            match g.exprs.get(&eid).ok_or("missing expr")?.kind {
                ExprKind::Let(val, body) => {
                    ctx = self.push(val, ctx)?;
                    eid = body;
                }
                ExprKind::Bvar(idx) => {
                    let (ve, vc) = self.lookup_bvar(ctx, idx)?;
                    eid = ve;
                    ctx = vc;
                }
                _ => return Ok((eid, ctx)),
            }
        }
        Err("Let/Bvar resolution step limit exceeded".into())
    }

    #[allow(clippy::type_complexity)]
    fn spine(
        &mut self,
        g: &ParsedExportGraph,
        eid: u64,
        ctx: usize,
    ) -> Result<(Vec<String>, Vec<(u64, usize)>), String> {
        let (mut cur_e, mut cur_c) = (eid, ctx);
        let mut args = Vec::new();
        for _ in 0..MAX_LET_STEPS {
            let (u, c) = self.resolve(g, cur_e, cur_c)?;
            cur_c = c;
            match &g.exprs.get(&u).ok_or("missing expr")?.kind {
                ExprKind::App(f, a) => {
                    args.push((*a, cur_c));
                    cur_e = *f;
                }
                ExprKind::Const(n) => {
                    args.reverse();
                    let segs = g.names.get(n).ok_or("missing const name")?.clone();
                    return Ok((segs, args));
                }
                _ => return Err("Challenge spec term has non-constant spine".into()),
            }
        }
        Err("Challenge spec spine step limit exceeded".into())
    }
}

/// Decodes a Lean `List` expression with strict visit/step budgets, transparently unwrapping
/// `ExprKind::Let` / `ExprKind::Bvar` chunks emitted by Lean 4's `expandListLit` (>= 32 elements)
/// and `List.append`. Strictly rejects `HAppend.hAppend` (untrusted typeclass instance).
fn lean_list_with_env(
    arena: &mut LetArena,
    g: &ParsedExportGraph,
    root_eid: u64,
    root_ctx: usize,
    max_len: usize,
) -> Result<Vec<(u64, usize)>, String> {
    let max_steps = max_len.saturating_mul(4).saturating_add(4_096);
    let mut steps = 0usize;
    let mut out = Vec::new();
    let mut stack = vec![(root_eid, root_ctx)];
    while let Some((mut eid, mut ctx)) = stack.pop() {
        loop {
            steps = steps.saturating_add(1);
            if steps > max_steps {
                return Err(format!("list decode step limit exceeded ({max_steps})"));
            }
            let (s, a) = arena.spine(g, eid, ctx)?;
            if seg_eq(&s, "List.nil") && a.len() == 1 {
                break;
            } else if seg_eq(&s, "List.cons") && a.len() == 3 {
                if out.len() >= max_len {
                    return Err(format!("list exceeds max length {max_len}"));
                }
                out.push(a[1]);
                eid = a[2].0;
                ctx = a[2].1;
            } else if seg_eq(&s, "List.append") && a.len() == 3 {
                stack.push(a[2]);
                eid = a[1].0;
                ctx = a[1].1;
            } else {
                return Err(format!("expected List, got '{}'", s.join(".")));
            }
        }
    }
    Ok(out)
}

// 1. Canonical Lean Kernel Export Decoders (on `ParsedExportGraph`)
fn seg_eq(segs: &[String], want: &str) -> bool {
    let mut it = want.split('.');
    segs.iter().all(|s| it.next() == Some(s.as_str())) && it.next().is_none()
}
fn sp_any(g: &ParsedExportGraph, eid: u64) -> Result<(Vec<String>, Vec<u64>), String> {
    expr_spine(g, eid).ok_or_else(|| "Challenge spec term has non-constant spine".into())
}
fn sp_eq(g: &ParsedExportGraph, eid: u64, head: &str, ar: usize) -> Result<Vec<u64>, String> {
    let (s, a) = sp_any(g, eid)?;
    if !seg_eq(&s, head) || a.len() != ar {
        return Err(format!(
            "expected {head}/{ar}, got {}/{}",
            s.join("."),
            a.len()
        ));
    }
    Ok(a)
}
enum NatFrame {
    Eval(u64, usize),
    Add(u64),
    CheckInstEq,
}

/// Iterative, step-bounded `Nat` decoder (zero recursion; cannot stack-overflow on deep
/// `Nat.succ` or nested `OfNat.ofNat` chains). Strictly verifies canonical `instOfNatNat`.
fn lean_nat_core(
    mut arena: Option<&mut LetArena>,
    g: &ParsedExportGraph,
    root_eid: u64,
    root_ctx: usize,
) -> Result<u64, String> {
    let mut work = vec![NatFrame::Eval(root_eid, root_ctx)];
    let mut vals: Vec<u64> = Vec::new();
    let mut steps = 0usize;
    while let Some(frame) = work.pop() {
        steps = steps.saturating_add(1);
        if steps > MAX_NAT_STEPS {
            return Err(format!(
                "Nat decoding step limit exceeded ({MAX_NAT_STEPS})"
            ));
        }
        match frame {
            NatFrame::Add(k) => {
                let v = vals.pop().ok_or("internal Nat eval underflow")?;
                vals.push(v.checked_add(k).ok_or("nat ovf")?);
            }
            NatFrame::CheckInstEq => {
                let inst_n = vals.pop().ok_or("internal Nat eval underflow")?;
                let n = vals.pop().ok_or("internal Nat eval underflow")?;
                if inst_n != n {
                    return Err("instOfNatNat mismatch".into());
                }
                vals.push(n);
            }
            NatFrame::Eval(mut eid, mut ctx) => {
                let mut succ_count = 0u64;
                loop {
                    let (u, cur_c) = match arena.as_deref_mut() {
                        Some(a) => a.resolve(g, eid, ctx)?,
                        None => (unwrap_mdata(g, eid).ok_or("bad mdata")?, 0),
                    };
                    if let ExprKind::NatLit(s) = &g.exprs.get(&u).ok_or("missing expr")?.kind {
                        let v = s.parse::<u64>().map_err(|_| "nat overflow")?;
                        vals.push(v.checked_add(succ_count).ok_or("nat ovf")?);
                        break;
                    }
                    let (s, a): (Vec<String>, Vec<(u64, usize)>) = match arena.as_deref_mut() {
                        Some(ar) => ar.spine(g, u, cur_c)?,
                        None => {
                            let (segs, raw_args) = sp_any(g, u)?;
                            (segs, raw_args.into_iter().map(|x| (x, 0)).collect())
                        }
                    };
                    if seg_eq(&s, "Nat.zero") && a.is_empty() {
                        vals.push(succ_count);
                        break;
                    } else if seg_eq(&s, "Nat.succ") && a.len() == 1 {
                        steps = steps.saturating_add(1);
                        if steps > MAX_NAT_STEPS {
                            return Err(format!(
                                "Nat decoding step limit exceeded ({MAX_NAT_STEPS})"
                            ));
                        }
                        succ_count = succ_count.checked_add(1).ok_or("nat ovf")?;
                        eid = a[0].0;
                        ctx = a[0].1;
                    } else if seg_eq(&s, "OfNat.ofNat") && a.len() == 3 {
                        let t0 = match arena.as_deref_mut() {
                            Some(ar) => ar.resolve(g, a[0].0, a[0].1)?.0,
                            None => a[0].0,
                        };
                        if !expr_is_const(g, t0, "Nat") {
                            return Err(format!("invalid Nat term '{}'", s.join(".")));
                        }
                        let (is, ia): (Vec<String>, Vec<(u64, usize)>) = match arena.as_deref_mut()
                        {
                            Some(ar) => ar.spine(g, a[2].0, a[2].1)?,
                            None => {
                                let (segs, raw_args) = sp_any(g, a[2].0)?;
                                (segs, raw_args.into_iter().map(|x| (x, 0)).collect())
                            }
                        };
                        if !seg_eq(&is, "instOfNatNat") || ia.len() != 1 {
                            return Err("instOfNatNat mismatch".into());
                        }
                        if succ_count > 0 {
                            work.push(NatFrame::Add(succ_count));
                        }
                        work.push(NatFrame::CheckInstEq);
                        work.push(NatFrame::Eval(ia[0].0, ia[0].1));
                        work.push(NatFrame::Eval(a[1].0, a[1].1));
                        break;
                    } else {
                        return Err(format!("invalid Nat term '{}'", s.join(".")));
                    }
                }
            }
        }
    }
    if vals.len() != 1 {
        return Err("internal Nat eval stack imbalance".into());
    }
    Ok(vals[0])
}

fn lean_nat(g: &ParsedExportGraph, eid: u64) -> Result<u64, String> {
    lean_nat_core(None, g, eid, 0)
}
fn lean_i64(g: &ParsedExportGraph, eid: u64) -> Result<i64, String> {
    let (s, a) = sp_any(g, eid)?;
    if seg_eq(&s, "Int.ofNat") && a.len() == 1 {
        i64::try_from(lean_nat(g, a[0])?).map_err(|_| "i64 ovf".into())
    } else if seg_eq(&s, "Int.negSucc") && a.len() == 1 {
        let k = lean_nat(g, a[0])?;
        if k == i64::MAX as u64 {
            Ok(i64::MIN)
        } else {
            i64::try_from(k)
                .map(|v| -1 - v)
                .map_err(|_| "i64 ovf".into())
        }
    } else if seg_eq(&s, "OfNat.ofNat") && a.len() == 3 && expr_is_const(g, a[0], "Int") {
        let n = lean_nat(g, a[1])?;
        let ia = sp_eq(g, a[2], "instOfNat", 1)?;
        if lean_nat(g, ia[0])? != n {
            return Err("Int instOfNat mismatch".into());
        }
        i64::try_from(n).map_err(|_| "i64 ovf".into())
    } else if seg_eq(&s, "Neg.neg")
        && a.len() == 3
        && expr_is_const(g, a[0], "Int")
        && expr_is_const(g, a[1], "Int.instNegInt")
    {
        let (is, ia) = sp_any(g, a[2])?;
        let n = if seg_eq(&is, "OfNat.ofNat") && ia.len() == 3 && expr_is_const(g, ia[0], "Int") {
            let n = lean_nat(g, ia[1])?;
            let inst_a = sp_eq(g, ia[2], "instOfNat", 1)?;
            if lean_nat(g, inst_a[0])? != n {
                return Err("Int instOfNat mismatch".into());
            }
            n
        } else if seg_eq(&is, "Int.ofNat") && ia.len() == 1 {
            lean_nat(g, ia[0])?
        } else {
            return Err("bad Neg Int".into());
        };
        if n == (i64::MAX as u64) + 1 {
            Ok(i64::MIN)
        } else {
            i64::try_from(n).map(|v| -v).map_err(|_| "i64 ovf".into())
        }
    } else {
        Err(format!("invalid Int term '{}'", s.join(".")))
    }
}
fn lean_bool(g: &ParsedExportGraph, eid: u64) -> Result<bool, String> {
    if expr_is_const(g, eid, "Bool.true") {
        Ok(true)
    } else if expr_is_const(g, eid, "Bool.false") {
        Ok(false)
    } else {
        Err("expected Bool".into())
    }
}
fn lean_str(g: &ParsedExportGraph, eid: u64) -> Result<&str, String> {
    match &g
        .exprs
        .get(&unwrap_mdata(g, eid).ok_or("mdata")?)
        .ok_or("expr")?
        .kind
    {
        ExprKind::StrLit(s) => Ok(s.as_str()),
        _ => Err("expected String".into()),
    }
}
fn lean_list(g: &ParsedExportGraph, eid: u64) -> Result<Vec<u64>, String> {
    let mut arena = LetArena::with_budget(4_096usize.saturating_mul(64).saturating_add(32_768));
    let items = lean_list_with_env(&mut arena, g, eid, 0, 4096)?;
    items
        .into_iter()
        .map(|(e, c)| Ok(arena.resolve(g, e, c)?.0))
        .collect()
}
fn lean_prod(g: &ParsedExportGraph, eid: u64) -> Result<(u64, u64), String> {
    let a = sp_eq(g, eid, "Prod.mk", 4)?;
    Ok((a[2], a[3]))
}

fn canon_var<'a>(segs: &'a [String], ty_name: &str) -> Result<&'a str, String> {
    if segs.len() == 5
        && segs[0] == "WrelaCore"
        && segs[1] == "Core"
        && segs[2] == "Canonical"
        && segs[3] == ty_name
    {
        Ok(segs[4].as_str())
    } else {
        Err(format!(
            "expected {CANON_PFX}{ty_name}.*, got '{}'",
            segs.join(".")
        ))
    }
}

fn lean_nat_env(
    arena: &mut LetArena,
    g: &ParsedExportGraph,
    eid: u64,
    ctx: usize,
) -> Result<u64, String> {
    lean_nat_core(Some(arena), g, eid, ctx)
}

fn lean_u32_bitvec_env(
    arena: &mut LetArena,
    g: &ParsedExportGraph,
    eid: u64,
    ctx: usize,
) -> Result<u32, String> {
    let (s, a) = arena.spine(g, eid, ctx)?;
    let n = if seg_eq(&s, "BitVec.ofNat")
        && a.len() == 2
        && lean_nat_env(arena, g, a[0].0, a[0].1)? == 32
    {
        lean_nat_env(arena, g, a[1].0, a[1].1)?
    } else if seg_eq(&s, "OfNat.ofNat") && a.len() == 3 {
        let (bvs, bva) = arena.spine(g, a[0].0, a[0].1)?;
        if !seg_eq(&bvs, "BitVec")
            || bva.len() != 1
            || lean_nat_env(arena, g, bva[0].0, bva[0].1)? != 32
        {
            return Err("non-32 BitVec".into());
        }
        let v = lean_nat_env(arena, g, a[1].0, a[1].1)?;
        let (is, ia) = arena.spine(g, a[2].0, a[2].1)?;
        if !seg_eq(&is, "BitVec.instOfNat")
            || ia.len() != 2
            || lean_nat_env(arena, g, ia[0].0, ia[0].1)? != 32
            || lean_nat_env(arena, g, ia[1].0, ia[1].1)? != v
        {
            return Err("BitVec.instOfNat 32 mismatch".into());
        }
        v
    } else {
        return Err(format!("invalid BitVec 32 term '{}'", s.join(".")));
    };
    u32::try_from(n).map_err(|_| "BitVec 32 value overflow".into())
}

pub fn lean_words_list(g: &ParsedExportGraph, eid: u64) -> Result<Vec<u32>, String> {
    let mut arena =
        LetArena::with_budget(MAX_LIST_DECODE.saturating_mul(64).saturating_add(32_768));
    let items = lean_list_with_env(&mut arena, g, eid, 0, MAX_LIST_DECODE)?;
    items
        .into_iter()
        .map(|(e, c)| lean_u32_bitvec_env(&mut arena, g, e, c))
        .collect()
}

fn lean_axis_bound(g: &ParsedExportGraph, eid: u64) -> Result<wrela_admit::cas::AxisBound, String> {
    let a = sp_eq(g, eid, "WrelaCore.Constitution.AxisBound.mk", 5)?;
    Ok(wrela_admit::cas::AxisBound {
        lin_num: lean_nat(g, a[0])?,
        lin_den: lean_nat(g, a[1])?,
        log_mul: lean_nat(g, a[2])?,
        quad_mul: lean_nat(g, a[3])?,
        const_val: lean_nat(g, a[4])?,
    })
}

pub fn lean_cost_bound(
    g: &ParsedExportGraph,
    eid: u64,
) -> Result<wrela_admit::cas::CostBound, String> {
    let a = sp_eq(g, eid, "WrelaCore.Constitution.CostBound.mk", 4)?;
    Ok(wrela_admit::cas::CostBound {
        alu: lean_axis_bound(g, a[0])?,
        mem: lean_axis_bound(g, a[1])?,
        branch: lean_axis_bound(g, a[2])?,
        mul_div: lean_axis_bound(g, a[3])?,
    })
}

fn lean_canon_binop(
    g: &ParsedExportGraph,
    eid: u64,
) -> Result<wrela_admit::canon_roundtrip::CanonBinOp, String> {
    use wrela_admit::canon_roundtrip::CanonBinOp;
    let (s, a) = sp_any(g, eid)?;
    if !a.is_empty() {
        return Err("CanonBinOp takes 0 args".into());
    }
    Ok(match canon_var(&s, "CanonBinOp")? {
        "iff" => CanonBinOp::Iff,
        "imp" => CanonBinOp::Imp,
        "or" => CanonBinOp::Or,
        "and" => CanonBinOp::And,
        "eq" => CanonBinOp::Eq,
        "ne" => CanonBinOp::Ne,
        "lt" => CanonBinOp::Lt,
        "le" => CanonBinOp::Le,
        "gt" => CanonBinOp::Gt,
        "ge" => CanonBinOp::Ge,
        "bitOr" => CanonBinOp::BitOr,
        "bitXor" => CanonBinOp::BitXor,
        "bitAnd" => CanonBinOp::BitAnd,
        "shl" => CanonBinOp::Shl,
        "shr" => CanonBinOp::Shr,
        "add" => CanonBinOp::Add,
        "sub" => CanonBinOp::Sub,
        "mul" => CanonBinOp::Mul,
        "div" => CanonBinOp::Div,
        "mod" => CanonBinOp::Mod,
        other => return Err(format!("unknown CanonBinOp.{other}")),
    })
}

fn lean_canon_unop(
    g: &ParsedExportGraph,
    eid: u64,
) -> Result<wrela_admit::canon_roundtrip::CanonUnOp, String> {
    use wrela_admit::canon_roundtrip::CanonUnOp;
    let (s, a) = sp_any(g, eid)?;
    if !a.is_empty() {
        return Err("CanonUnOp takes 0 args".into());
    }
    Ok(match canon_var(&s, "CanonUnOp")? {
        "not" => CanonUnOp::Not,
        "neg" => CanonUnOp::Neg,
        "bitNot" => CanonUnOp::BitNot,
        other => return Err(format!("unknown CanonUnOp.{other}")),
    })
}

fn lean_canon_quant(
    g: &ParsedExportGraph,
    eid: u64,
) -> Result<wrela_admit::canon_roundtrip::CanonQuantKind, String> {
    use wrela_admit::canon_roundtrip::CanonQuantKind;
    let (s, a) = sp_any(g, eid)?;
    if !a.is_empty() {
        return Err("CanonQuantKind takes 0 args".into());
    }
    Ok(match canon_var(&s, "CanonQuantKind")? {
        "forallQ" => CanonQuantKind::Forall,
        "existsQ" => CanonQuantKind::Exists,
        "sumQ" => CanonQuantKind::Sum,
        "countQ" => CanonQuantKind::Count,
        other => return Err(format!("unknown CanonQuantKind.{other}")),
    })
}

fn lean_canon_tie(
    g: &ParsedExportGraph,
    eid: u64,
) -> Result<wrela_admit::canon_roundtrip::CanonTiePolicy, String> {
    use wrela_admit::canon_roundtrip::CanonTiePolicy;
    let (s, a) = sp_any(g, eid)?;
    if !a.is_empty() {
        return Err("CanonTiePolicy takes 0 args".into());
    }
    Ok(match canon_var(&s, "CanonTiePolicy")? {
        "any" => CanonTiePolicy::Any,
        "smallest" => CanonTiePolicy::Smallest,
        "largest" => CanonTiePolicy::Largest,
        "lexicographic" => CanonTiePolicy::Lexicographic,
        "unique" => CanonTiePolicy::Unique,
        other => return Err(format!("unknown CanonTiePolicy.{other}")),
    })
}

fn lean_canon_durability(
    g: &ParsedExportGraph,
    eid: u64,
) -> Result<wrela_admit::canon_roundtrip::CanonDurability, String> {
    use wrela_admit::canon_roundtrip::CanonDurability;
    let (s, a) = sp_any(g, eid)?;
    if !a.is_empty() {
        return Err("CanonDurability takes 0 args".into());
    }
    Ok(match canon_var(&s, "CanonDurability")? {
        "durable" => CanonDurability::Durable,
        "ephemeral" => CanonDurability::Ephemeral,
        "secret" => CanonDurability::Secret,
        other => return Err(format!("unknown CanonDurability.{other}")),
    })
}

fn lean_canon_mem_mode(
    g: &ParsedExportGraph,
    eid: u64,
) -> Result<wrela_admit::canon_roundtrip::CanonMemoryMode, String> {
    use wrela_admit::canon_roundtrip::CanonMemoryMode;
    let (s, a) = sp_any(g, eid)?;
    if !a.is_empty() {
        return Err("CanonMemoryMode takes 0 args".into());
    }
    Ok(match canon_var(&s, "CanonMemoryMode")? {
        "privateMem" => CanonMemoryMode::Private,
        "sharedRegions" => CanonMemoryMode::SharedRegions,
        other => return Err(format!("unknown CanonMemoryMode.{other}")),
    })
}

fn lean_canon_type(
    g: &ParsedExportGraph,
    eid: u64,
    depth: usize,
) -> Result<wrela_admit::canon_roundtrip::CanonType, String> {
    use wrela_admit::canon_roundtrip::CanonType;
    if depth > wrela_admit::canon_roundtrip::CANON_MAX_DEPTH {
        return Err("CanonType depth > 64".into());
    }
    let (s, a) = sp_any(g, eid)?;
    Ok(match (canon_var(&s, "CanonType")?, a.as_slice()) {
        ("unit", []) => CanonType::Unit,
        ("bool", []) => CanonType::Bool,
        ("u8", []) => CanonType::U8,
        ("u64", []) => CanonType::U64,
        ("i64", []) => CanonType::I64,
        ("int", []) => CanonType::Int,
        ("rat", []) => CanonType::Rat,
        ("bitVec", [w]) => CanonType::BitVec(lean_nat(g, *w)?),
        ("seq", [el, mn, mx]) => CanonType::Seq {
            elem: Box::new(lean_canon_type(g, *el, depth + 1)?),
            min_len: lean_nat(g, *mn)?,
            max_len: lean_nat(g, *mx)?,
        },
        ("map", [k, v, cap]) => CanonType::Map {
            key: Box::new(lean_canon_type(g, *k, depth + 1)?),
            val: Box::new(lean_canon_type(g, *v, depth + 1)?),
            max_cap: lean_nat(g, *cap)?,
        },
        ("result", [ok, err]) => CanonType::Result {
            ok: Box::new(lean_canon_type(g, *ok, depth + 1)?),
            err: Box::new(lean_canon_type(g, *err, depth + 1)?),
        },
        ("option", [inn]) => CanonType::Option(Box::new(lean_canon_type(g, *inn, depth + 1)?)),
        ("named", [nm]) => CanonType::Named(lean_str(g, *nm)?.into()),
        ("linear", [inn]) => CanonType::Linear(Box::new(lean_canon_type(g, *inn, depth + 1)?)),
        ("secret", [inn]) => CanonType::Secret(Box::new(lean_canon_type(g, *inn, depth + 1)?)),
        (v, _) => return Err(format!("bad CanonType.{v}/{}", a.len())),
    })
}

fn lean_canon_expr(
    g: &ParsedExportGraph,
    eid: u64,
    depth: usize,
) -> Result<wrela_admit::canon_roundtrip::CanonExpr, String> {
    use wrela_admit::canon_roundtrip::CanonExpr;
    if depth > wrela_admit::canon_roundtrip::CANON_MAX_DEPTH {
        return Err("CanonExpr depth > 64".into());
    }
    let (s, a) = sp_any(g, eid)?;
    Ok(match (canon_var(&s, "CanonExpr")?, a.as_slice()) {
        ("unitLit", []) => CanonExpr::UnitLit,
        ("boolLit", [b]) => CanonExpr::BoolLit(lean_bool(g, *b)?),
        ("u64Lit", [v]) => CanonExpr::U64Lit(lean_nat(g, *v)?),
        ("i64Lit", [v]) => CanonExpr::I64Lit(lean_i64(g, *v)?),
        ("ratLit", [n, d]) => CanonExpr::RatLit {
            num: lean_i64(g, *n)?,
            den: lean_nat(g, *d)?,
        },
        ("strLit", [st]) => CanonExpr::StrLit(lean_str(g, *st)?.into()),
        ("var", [nm]) => CanonExpr::Var(lean_str(g, *nm)?.into()),
        ("old", [nm]) => CanonExpr::Old(lean_str(g, *nm)?.into()),
        ("next", [nm]) => CanonExpr::Next(lean_str(g, *nm)?.into()),
        ("field", [base, fnm]) => CanonExpr::Field {
            base: Box::new(lean_canon_expr(g, *base, depth + 1)?),
            field: lean_str(g, *fnm)?.into(),
        },
        ("index", [base, idx]) => CanonExpr::Index {
            base: Box::new(lean_canon_expr(g, *base, depth + 1)?),
            idx: Box::new(lean_canon_expr(g, *idx, depth + 1)?),
        },
        ("call", [fnm, args]) => CanonExpr::Call {
            func: lean_str(g, *fnm)?.into(),
            args: lean_list(g, *args)?
                .into_iter()
                .map(|x| lean_canon_expr(g, x, depth + 1))
                .collect::<Result<_, _>>()?,
        },
        ("unOp", [op, arg]) => CanonExpr::UnOp {
            op: lean_canon_unop(g, *op)?,
            arg: Box::new(lean_canon_expr(g, *arg, depth + 1)?),
        },
        ("binOp", [op, lhs, rhs]) => CanonExpr::BinOp {
            op: lean_canon_binop(g, *op)?,
            lhs: Box::new(lean_canon_expr(g, *lhs, depth + 1)?),
            rhs: Box::new(lean_canon_expr(g, *rhs, depth + 1)?),
        },
        ("letE", [nm, val, body]) => CanonExpr::Let {
            name: lean_str(g, *nm)?.into(),
            val: Box::new(lean_canon_expr(g, *val, depth + 1)?),
            body: Box::new(lean_canon_expr(g, *body, depth + 1)?),
        },
        ("ifE", [c, t, e]) => CanonExpr::If {
            cond: Box::new(lean_canon_expr(g, *c, depth + 1)?),
            then_e: Box::new(lean_canon_expr(g, *t, depth + 1)?),
            else_e: Box::new(lean_canon_expr(g, *e, depth + 1)?),
        },
        ("matchE", [sc, arms]) => {
            let mut decoded_arms = Vec::new();
            for arm_eid in lean_list(g, *arms)? {
                let (ctor_e, rest) = lean_prod(g, arm_eid)?;
                let (binds_e, body_e) = lean_prod(g, rest)?;
                let binds = lean_list(g, binds_e)?
                    .into_iter()
                    .map(|b| Ok(lean_str(g, b)?.to_string()))
                    .collect::<Result<Vec<_>, String>>()?;
                decoded_arms.push((
                    lean_str(g, ctor_e)?.to_string(),
                    binds,
                    lean_canon_expr(g, body_e, depth + 1)?,
                ));
            }
            CanonExpr::Match {
                scrut: Box::new(lean_canon_expr(g, *sc, depth + 1)?),
                arms: decoded_arms,
            }
        }
        ("quant", [k, vnm, lo, hi, body]) => CanonExpr::Quant {
            kind: lean_canon_quant(g, *k)?,
            var: lean_str(g, *vnm)?.into(),
            lo: Box::new(lean_canon_expr(g, *lo, depth + 1)?),
            hi: Box::new(lean_canon_expr(g, *hi, depth + 1)?),
            body: Box::new(lean_canon_expr(g, *body, depth + 1)?),
        },
        (v, _) => return Err(format!("bad CanonExpr.{v}/{}", a.len())),
    })
}

fn lean_canon_param(
    g: &ParsedExportGraph,
    eid: u64,
) -> Result<wrela_admit::canon_roundtrip::CanonParam, String> {
    let a = sp_eq(g, eid, &format!("{CANON_PFX}CanonParam.mk"), 2)?;
    Ok(wrela_admit::canon_roundtrip::CanonParam {
        name: lean_str(g, a[0])?.into(),
        ty: lean_canon_type(g, a[1], 0)?,
    })
}

pub fn lean_canon_behavior(
    g: &ParsedExportGraph,
    eid: u64,
) -> Result<wrela_admit::canon_roundtrip::CanonBehavior, String> {
    use wrela_admit::canon_roundtrip::*;
    let (s, a) = sp_any(g, eid)?;
    match (canon_var(&s, "CanonBehavior")?, a.as_slice()) {
        ("pure", [x]) => {
            let p = sp_eq(g, *x, &format!("{CANON_PFX}CanonPure.mk"), 7)?;
            Ok(CanonBehavior::Pure(CanonPure {
                name: lean_str(g, p[0])?.into(),
                params: lean_list(g, p[1])?
                    .into_iter()
                    .map(|e| lean_canon_param(g, e))
                    .collect::<Result<_, _>>()?,
                ret_ty: lean_canon_type(g, p[2], 0)?,
                dom: lean_canon_expr(g, p[3], 0)?,
                accept: lean_canon_expr(g, p[4], 0)?,
                ensure: lean_canon_expr(g, p[5], 0)?,
                tie: lean_canon_tie(g, p[6])?,
            }))
        }
        ("transition", [x]) => {
            let t = sp_eq(g, *x, &format!("{CANON_PFX}CanonTransition.mk"), 6)?;
            let states = lean_list(g, t[1])?
                .into_iter()
                .map(|se| {
                    let sa = sp_eq(g, se, &format!("{CANON_PFX}CanonStateField.mk"), 4)?;
                    Ok(CanonStateField {
                        durability: lean_canon_durability(g, sa[0])?,
                        name: lean_str(g, sa[1])?.into(),
                        ty: lean_canon_type(g, sa[2], 0)?,
                        init: lean_canon_expr(g, sa[3], 0)?,
                    })
                })
                .collect::<Result<Vec<_>, String>>()?;
            let handlers = lean_list(g, t[2])?
                .into_iter()
                .map(|he| {
                    let ha = sp_eq(g, he, &format!("{CANON_PFX}CanonHandler.mk"), 9)?;
                    let emits = lean_list(g, ha[7])?
                        .into_iter()
                        .map(|ee| {
                            let ea = sp_eq(g, ee, &format!("{CANON_PFX}CanonEffectCall.mk"), 2)?;
                            Ok(CanonEffectCall {
                                name: lean_str(g, ea[0])?.into(),
                                args: lean_list(g, ea[1])?
                                    .into_iter()
                                    .map(|ae| lean_canon_expr(g, ae, 0))
                                    .collect::<Result<_, _>>()?,
                            })
                        })
                        .collect::<Result<Vec<_>, String>>()?;
                    Ok(CanonHandler {
                        name: lean_str(g, ha[0])?.into(),
                        params: lean_list(g, ha[1])?
                            .into_iter()
                            .map(|pe| lean_canon_param(g, pe))
                            .collect::<Result<_, _>>()?,
                        ok_ty: lean_canon_type(g, ha[2], 0)?,
                        err_ty: lean_canon_type(g, ha[3], 0)?,
                        dom: lean_canon_expr(g, ha[4], 0)?,
                        accept: lean_canon_expr(g, ha[5], 0)?,
                        changes: lean_list(g, ha[6])?
                            .into_iter()
                            .map(|ce| Ok(lean_str(g, ce)?.to_string()))
                            .collect::<Result<_, String>>()?,
                        emits,
                        ensure: lean_canon_expr(g, ha[8], 0)?,
                    })
                })
                .collect::<Result<Vec<_>, String>>()?;
            let invariants = lean_list(g, t[3])?
                .into_iter()
                .map(|ie| lean_canon_expr(g, ie, 0))
                .collect::<Result<Vec<_>, String>>()?;
            let conserves = lean_list(g, t[4])?
                .into_iter()
                .map(|ce| lean_canon_expr(g, ce, 0))
                .collect::<Result<Vec<_>, String>>()?;
            let releases = lean_list(g, t[5])?
                .into_iter()
                .map(|re| {
                    let ra = sp_eq(g, re, &format!("{CANON_PFX}CanonRelease.mk"), 4)?;
                    Ok(CanonRelease {
                        name: lean_str(g, ra[0])?.into(),
                        handler: lean_str(g, ra[1])?.into(),
                        when_e: lean_canon_expr(g, ra[2], 0)?,
                        reveal_e: lean_canon_expr(g, ra[3], 0)?,
                    })
                })
                .collect::<Result<Vec<_>, String>>()?;
            Ok(CanonBehavior::Transition(CanonTransition {
                name: lean_str(g, t[0])?.into(),
                states,
                handlers,
                invariants,
                conserves,
                releases,
            }))
        }
        ("birel", [x]) => {
            let b = sp_eq(g, *x, &format!("{CANON_PFX}CanonBiRel.mk"), 10)?;
            Ok(CanonBehavior::BiRel(CanonBiRel {
                name: lean_str(g, b[0])?.into(),
                a_name: lean_str(g, b[1])?.into(),
                a_ty: lean_canon_type(g, b[2], 0)?,
                b_name: lean_str(g, b[3])?.into(),
                b_ty: lean_canon_type(g, b[4], 0)?,
                dom_fwd: lean_canon_expr(g, b[5], 0)?,
                dom_inv: lean_canon_expr(g, b[6], 0)?,
                canon_a: lean_canon_expr(g, b[7], 0)?,
                canon_b: lean_canon_expr(g, b[8], 0)?,
                rel: lean_canon_expr(g, b[9], 0)?,
            }))
        }
        ("compose", [x]) => {
            let c = sp_eq(g, *x, &format!("{CANON_PFX}CanonCompose.mk"), 4)?;
            let children = lean_list(g, c[1])?
                .into_iter()
                .map(|che| {
                    let ca = sp_eq(g, che, &format!("{CANON_PFX}CanonChild.mk"), 2)?;
                    Ok(CanonChild {
                        alias: lean_str(g, ca[0])?.into(),
                        behavior_id_hex: lean_str(g, ca[1])?.into(),
                    })
                })
                .collect::<Result<Vec<_>, String>>()?;
            let routes = lean_list(g, c[2])?
                .into_iter()
                .map(|rte| {
                    let ra = sp_eq(g, rte, &format!("{CANON_PFX}CanonRoute.mk"), 4)?;
                    Ok(CanonRoute {
                        src_alias: lean_str(g, ra[0])?.into(),
                        src_eff: lean_str(g, ra[1])?.into(),
                        dst_alias: lean_str(g, ra[2])?.into(),
                        dst_cmd: lean_str(g, ra[3])?.into(),
                    })
                })
                .collect::<Result<Vec<_>, String>>()?;
            let invariants = lean_list(g, c[3])?
                .into_iter()
                .map(|ie| lean_canon_expr(g, ie, 0))
                .collect::<Result<Vec<_>, String>>()?;
            Ok(CanonBehavior::Compose(CanonCompose {
                name: lean_str(g, c[0])?.into(),
                children,
                routes,
                invariants,
            }))
        }
        (v, _) => Err(format!("bad CanonBehavior.{v}/{}", a.len())),
    }
}

pub fn lean_canon_deploy(
    g: &ParsedExportGraph,
    eid: u64,
) -> Result<wrela_admit::canon_roundtrip::CanonDeploy, String> {
    use wrela_admit::canon_roundtrip::{CanonDeploy, CanonStepBudget};
    let d = sp_eq(g, eid, &format!("{CANON_PFX}CanonDeploy.mk"), 7)?;
    let sb = sp_eq(g, d[2], &format!("{CANON_PFX}CanonStepBudget.mk"), 5)?;
    let extra_constraints = lean_list(g, d[6])?
        .into_iter()
        .map(|kv| {
            let (k, v) = lean_prod(g, kv)?;
            Ok((lean_str(g, k)?.to_string(), lean_str(g, v)?.to_string()))
        })
        .collect::<Result<Vec<_>, String>>()?;
    Ok(CanonDeploy {
        checker_version: lean_nat(g, d[0])?,
        target: lean_str(g, d[1])?.into(),
        step_budget: CanonStepBudget {
            lin_num: lean_nat(g, sb[0])?,
            lin_den: lean_nat(g, sb[1])?,
            log_mul: lean_nat(g, sb[2])?,
            quad_mul: lean_nat(g, sb[3])?,
            const_val: lean_nat(g, sb[4])?,
        },
        max_effects: lean_nat(g, d[3])?,
        max_mem_bytes: lean_nat(g, d[4])?,
        memory_mode: lean_canon_mem_mode(g, d[5])?,
        extra_constraints,
    })
}

pub fn lean_canon_nat(g: &ParsedExportGraph, eid: u64) -> Result<u64, String> {
    lean_nat(g, eid)
}

pub fn lean_canon_is_empty_list(g: &ParsedExportGraph, eid: u64) -> Result<bool, String> {
    Ok(lean_list(g, eid)?.is_empty())
}

fn lean_u8(g: &ParsedExportGraph, eid: u64) -> Result<u8, String> {
    let (s, a) = sp_any(g, eid)?;
    if seg_eq(&s, "UInt8.ofNat") && a.len() == 1 {
        let n = lean_nat(g, a[0])?;
        u8::try_from(n).map_err(|_| format!("UInt8.ofNat overflow: {n}"))
    } else if seg_eq(&s, "OfNat.ofNat") && a.len() == 3 && expr_is_const(g, a[0], "UInt8") {
        let n = lean_nat(g, a[1])?;
        let ia = sp_eq(g, a[2], "UInt8.instOfNat", 1)?;
        if lean_nat(g, ia[0])? != n {
            return Err("UInt8.instOfNat mismatch".into());
        }
        u8::try_from(n).map_err(|_| format!("UInt8 OfNat overflow: {n}"))
    } else if seg_eq(&s, "UInt8.mk") && a.len() == 1 {
        let (bs, ba) = sp_any(g, a[0])?;
        if seg_eq(&bs, "BitVec.ofNat") && ba.len() == 2 && lean_nat(g, ba[0])? == 8 {
            let n = lean_nat(g, ba[1])?;
            u8::try_from(n).map_err(|_| format!("UInt8.mk overflow: {n}"))
        } else {
            Err(format!("invalid UInt8.mk inner '{}'", bs.join(".")))
        }
    } else {
        Err(format!("invalid UInt8 term '{}'", s.join(".")))
    }
}

/// Decodes a Lean `List UInt8` term from `Challenge.ndjson`: accepts either
/// `WrelaCore.Grammar.asciiBytes <StrLit>` (compact single-node ASCII literal) or an explicit
/// `List UInt8` cons-chain up to `CANON_MAX_BYTES`.
pub fn lean_canon_bytes(g: &ParsedExportGraph, eid: u64) -> Result<Vec<u8>, String> {
    let mut arena = LetArena::with_budget(
        wrela_admit::canon_roundtrip::CANON_MAX_BYTES
            .saturating_mul(64)
            .saturating_add(32_768),
    );
    let (s, a) = arena.spine(g, eid, 0)?;
    if seg_eq(&s, "WrelaCore.Grammar.asciiBytes") && a.len() == 1 {
        let (u, _) = arena.resolve(g, a[0].0, a[0].1)?;
        let raw = lean_str(g, u)?;
        if !raw.is_ascii() {
            return Err("WrelaCore.Grammar.asciiBytes argument must be valid ASCII".into());
        }
        if raw.len() > wrela_admit::canon_roundtrip::CANON_MAX_BYTES {
            return Err("WrelaCore.Grammar.asciiBytes exceeds CANON_MAX_BYTES".into());
        }
        return Ok(raw.as_bytes().to_vec());
    }
    if seg_eq(&s, "WrelaCore.Core.ElaborationWitness.hexBytes") && a.len() == 1 {
        let (u, _) = arena.resolve(g, a[0].0, a[0].1)?;
        let raw = lean_str(g, u)?;
        let bs = raw.as_bytes();
        if !bs.len().is_multiple_of(2)
            || bs.len() / 2 > wrela_admit::canon_roundtrip::CANON_MAX_BYTES
        {
            return Err("hexBytes argument has invalid length".into());
        }
        let nib = |b: u8| -> Result<u8, String> {
            match b {
                b'0'..=b'9' => Ok(b - b'0'),
                b'a'..=b'f' => Ok(b - b'a' + 10),
                _ => Err(format!("invalid lowercase hex byte 0x{b:02x} in hexBytes")),
            }
        };
        let mut out = Vec::with_capacity(bs.len() / 2);
        for chunk in bs.as_chunks::<2>().0 {
            out.push((nib(chunk[0])? << 4) | nib(chunk[1])?);
        }
        return Ok(out);
    }
    let items = lean_list_with_env(
        &mut arena,
        g,
        eid,
        0,
        wrela_admit::canon_roundtrip::CANON_MAX_BYTES,
    )?;
    items
        .into_iter()
        .map(|(e, c)| {
            let (u, _) = arena.resolve(g, e, c)?;
            lean_u8(g, u)
        })
        .collect()
}

/// Decodes `List (String × List UInt8)` import pins directly from `Challenge.ndjson`.
pub fn lean_canon_import_pins(
    g: &ParsedExportGraph,
    eid: u64,
) -> Result<Vec<(String, Vec<u8>)>, String> {
    lean_list(g, eid)?
        .into_iter()
        .map(|entry| {
            let (pkg_e, bytes_e) = lean_prod(g, entry)?;
            let pkg = lean_str(g, pkg_e)?.to_string();
            let raw = lean_canon_bytes(g, bytes_e)?;
            Ok((pkg, raw))
        })
        .collect()
}

pub fn lean_option_bytes(g: &ParsedExportGraph, eid: u64) -> Result<Option<Vec<u8>>, String> {
    let (s, a) = sp_any(g, eid)?;
    if seg_eq(&s, "Option.none") && a.len() == 1 {
        Ok(None)
    } else if seg_eq(&s, "Option.some") && a.len() == 2 {
        Ok(Some(lean_canon_bytes(g, a[1])?))
    } else {
        Err(format!(
            "expected Option (List UInt8), got '{}'",
            s.join(".")
        ))
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DecodedWasmCostVec {
    pub alu: u64,
    pub mem: u64,
    pub branch: u64,
    pub mul_div: u64,
    pub call: u64,
}

impl DecodedWasmCostVec {
    pub fn total(&self) -> u64 {
        self.alu
            .saturating_add(self.mem)
            .saturating_add(self.branch)
            .saturating_add(self.mul_div)
            .saturating_add(self.call)
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DecodedWasmAppContract {
    pub is_private_profile: bool,
    pub layout_name: String,
    pub layout_mem_bytes: u64,
    pub entry_name: String,
    pub is_i32_pair_to_i32: bool,
    pub expected_digest: Option<Vec<u8>>,
    pub fuel_limit: u64,
    pub cost_bound: DecodedWasmCostVec,
}

fn lean_wasm_private_layout(g: &ParsedExportGraph, eid: u64) -> Result<(String, u64), String> {
    let (s, a) = sp_any(g, eid)?;
    if a.is_empty() && seg_eq(&s, "WrelaTargets.Isa.WasmTarget.standardPrivateLayout") {
        Ok(("standardPrivateLayout".into(), 36 * 65_536))
    } else if a.is_empty() && seg_eq(&s, "WrelaTargets.Isa.WasmTarget.compactPrivateLayout") {
        Ok(("compactPrivateLayout".into(), 2 * 65_536))
    } else {
        Err(format!(
            "Wasm layout must be WrelaTargets.Isa.WasmTarget.standardPrivateLayout or compactPrivateLayout, got '{}'",
            s.join(".")
        ))
    }
}

fn lean_wasm_cost_vec(g: &ParsedExportGraph, eid: u64) -> Result<DecodedWasmCostVec, String> {
    let (s, a) = sp_any(g, eid)?;
    if a.is_empty() && seg_eq(&s, "WrelaTargets.Isa.Wasm.WasmCostVec.zero") {
        return Ok(DecodedWasmCostVec {
            alu: 0,
            mem: 0,
            branch: 0,
            mul_div: 0,
            call: 0,
        });
    }
    let a = sp_eq(g, eid, "WrelaTargets.Isa.Wasm.WasmCostVec.mk", 5)?;
    Ok(DecodedWasmCostVec {
        alu: lean_nat(g, a[0])?,
        mem: lean_nat(g, a[1])?,
        branch: lean_nat(g, a[2])?,
        mul_div: lean_nat(g, a[3])?,
        call: lean_nat(g, a[4])?,
    })
}

pub fn lean_wasm_app_contract(
    g: &ParsedExportGraph,
    eid: u64,
) -> Result<DecodedWasmAppContract, String> {
    let a = sp_eq(g, eid, "WrelaTargets.Isa.WasmTarget.WasmAppContract.mk", 7)?;
    let (ps, pa) = sp_any(g, a[0])?;
    if !pa.is_empty() {
        return Err("WasmExecProfile takes 0 args".into());
    }
    let is_private_profile = if seg_eq(
        &ps,
        "WrelaTargets.Isa.WasmTarget.WasmExecProfile.wasm_int_private",
    ) {
        true
    } else if seg_eq(
        &ps,
        "WrelaTargets.Isa.WasmTarget.WasmExecProfile.wasm_frame_adapter",
    ) {
        false
    } else {
        return Err(format!("unknown WasmExecProfile '{}'", ps.join(".")));
    };
    let (layout_name, layout_mem_bytes) = lean_wasm_private_layout(g, a[1])?;
    let entry_name = lean_str(g, a[2])?.to_string();
    let (es, ea) = sp_any(g, a[3])?;
    let is_i32_pair_to_i32 = if !ea.is_empty() {
        return Err(format!("unsupported WasmEntrySig '{}'", es.join(".")));
    } else if seg_eq(&es, "WrelaTargets.Isa.WasmTarget.WasmEntrySig.i32PairToI32") {
        true
    } else if seg_eq(&es, "WrelaTargets.Isa.WasmTarget.WasmEntrySig.i64PairToI64") {
        false
    } else {
        return Err(format!("unsupported WasmEntrySig '{}'", es.join(".")));
    };
    let expected_digest = lean_option_bytes(g, a[4])?;
    let fuel_limit = lean_nat(g, a[5])?;
    let cost_bound = lean_wasm_cost_vec(g, a[6])?;
    Ok(DecodedWasmAppContract {
        is_private_profile,
        layout_name,
        layout_mem_bytes,
        entry_name,
        is_i32_pair_to_i32,
        expected_digest,
        fuel_limit,
        cost_bound,
    })
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DecodedWasmSimdCostVec {
    pub alu: u64,
    pub mem: u64,
    pub branch: u64,
    pub mul_div: u64,
    pub call: u64,
    pub simd: u64,
}

impl DecodedWasmSimdCostVec {
    pub fn total(&self) -> u64 {
        self.alu
            .saturating_add(self.mem)
            .saturating_add(self.branch)
            .saturating_add(self.mul_div)
            .saturating_add(self.call)
            .saturating_add(self.simd)
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DecodedWasmSimdAppContract {
    pub is_simd_private_profile: bool,
    pub layout_name: String,
    pub layout_mem_bytes: u64,
    pub entry_name: String,
    pub is_i32_pair_to_i32: bool,
    pub expected_digest: Option<Vec<u8>>,
    pub fuel_limit: u64,
    pub cost_bound: DecodedWasmSimdCostVec,
}

fn lean_wasm_simd_cost_vec(
    g: &ParsedExportGraph,
    eid: u64,
) -> Result<DecodedWasmSimdCostVec, String> {
    let (s, a) = sp_any(g, eid)?;
    if a.is_empty() && seg_eq(&s, "WrelaTargets.Isa.WasmSimd.WasmSimdCostVec.zero") {
        return Ok(DecodedWasmSimdCostVec {
            alu: 0,
            mem: 0,
            branch: 0,
            mul_div: 0,
            call: 0,
            simd: 0,
        });
    }
    let a = sp_eq(g, eid, "WrelaTargets.Isa.WasmSimd.WasmSimdCostVec.mk", 6)?;
    Ok(DecodedWasmSimdCostVec {
        alu: lean_nat(g, a[0])?,
        mem: lean_nat(g, a[1])?,
        branch: lean_nat(g, a[2])?,
        mul_div: lean_nat(g, a[3])?,
        call: lean_nat(g, a[4])?,
        simd: lean_nat(g, a[5])?,
    })
}

pub fn lean_wasm_simd_app_contract(
    g: &ParsedExportGraph,
    eid: u64,
) -> Result<DecodedWasmSimdAppContract, String> {
    let a = sp_eq(
        g,
        eid,
        "WrelaTargets.Isa.WasmSimdTarget.WasmSimdAppContract.mk",
        7,
    )?;
    let (ps, pa) = sp_any(g, a[0])?;
    if !pa.is_empty() {
        return Err("WasmSimdExecProfile takes 0 args".into());
    }
    let is_simd_private_profile = seg_eq(
        &ps,
        "WrelaTargets.Isa.WasmSimdTarget.WasmSimdExecProfile.wasm_simd128_private",
    );
    if !is_simd_private_profile {
        return Err(format!("unknown WasmSimdExecProfile '{}'", ps.join(".")));
    }
    let (layout_name, layout_mem_bytes) = lean_wasm_private_layout(g, a[1])?;
    let entry_name = lean_str(g, a[2])?.to_string();
    let (es, ea) = sp_any(g, a[3])?;
    let is_i32_pair_to_i32 = if !ea.is_empty() {
        return Err(format!("unsupported WasmEntrySig '{}'", es.join(".")));
    } else if seg_eq(&es, "WrelaTargets.Isa.WasmTarget.WasmEntrySig.i32PairToI32") {
        true
    } else if seg_eq(&es, "WrelaTargets.Isa.WasmTarget.WasmEntrySig.i64PairToI64") {
        false
    } else {
        return Err(format!("unsupported WasmEntrySig '{}'", es.join(".")));
    };
    let expected_digest = lean_option_bytes(g, a[4])?;
    let fuel_limit = lean_nat(g, a[5])?;
    let cost_bound = lean_wasm_simd_cost_vec(g, a[6])?;
    Ok(DecodedWasmSimdAppContract {
        is_simd_private_profile,
        layout_name,
        layout_mem_bytes,
        entry_name,
        is_i32_pair_to_i32,
        expected_digest,
        fuel_limit,
        cost_bound,
    })
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DecodedWasmSharedRegionsAppContract {
    pub target_name: String,
    pub is_simd: bool,
    pub pages: u64,
    pub entry_name: String,
    pub min_workers: u64,
    pub max_workers: u64,
    pub expected_digest: Option<Vec<u8>>,
    pub fuel_limit: u64,
    pub cost_bound: DecodedWasmSimdCostVec,
}

impl DecodedWasmSharedRegionsAppContract {
    pub fn mem_bytes(&self) -> u64 {
        self.pages.saturating_mul(65_536)
    }
}

pub fn lean_wasm_shared_regions_app_contract(
    g: &ParsedExportGraph,
    eid: u64,
) -> Result<DecodedWasmSharedRegionsAppContract, String> {
    let a = sp_eq(
        g,
        eid,
        "WrelaTargets.Isa.WasmSharedRegionsTarget.WasmSharedRegionsAppContract.mk",
        8,
    )?;
    let (ps, pa) = sp_any(g, a[0])?;
    if !pa.is_empty() {
        return Err("WasmSharedRegionsExecProfile takes 0 args".into());
    }
    let (target_name, is_simd) = if seg_eq(
        &ps,
        "WrelaTargets.Isa.WasmSharedRegionsTarget.WasmSharedRegionsExecProfile.wasm_shared_regions_scalar",
    ) {
        ("wasm_shared_regions".to_string(), false)
    } else if seg_eq(
        &ps,
        "WrelaTargets.Isa.WasmSharedRegionsTarget.WasmSharedRegionsExecProfile.wasm_shared_regions_simd128",
    ) {
        ("wasm_shared_regions_simd128".to_string(), true)
    } else {
        return Err(format!(
            "unknown WasmSharedRegionsExecProfile '{}'",
            ps.join(".")
        ));
    };
    let pages = lean_nat(g, a[1])?;
    let entry_name = lean_str(g, a[2])?.to_string();
    let min_workers = lean_nat(g, a[3])?;
    let max_workers = lean_nat(g, a[4])?;
    let expected_digest = lean_option_bytes(g, a[5])?;
    let fuel_limit = lean_nat(g, a[6])?;
    let cost_bound = lean_wasm_simd_cost_vec(g, a[7])?;
    Ok(DecodedWasmSharedRegionsAppContract {
        target_name,
        is_simd,
        pages,
        entry_name,
        min_workers,
        max_workers,
        expected_digest,
        fuel_limit,
        cost_bound,
    })
}

pub fn lean_wasm_adapter_profile(
    g: &ParsedExportGraph,
    eid: u64,
) -> Result<(bool, String, Vec<u8>), String> {
    let a = sp_eq(
        g,
        eid,
        "WrelaTargets.Isa.WasmTarget.WasmFrameAdapterProfile.mk",
        3,
    )?;
    let (ps, pa) = sp_any(g, a[0])?;
    if !pa.is_empty() {
        return Err("WasmExecProfile takes 0 args".into());
    }
    let is_adapter_profile = seg_eq(
        &ps,
        "WrelaTargets.Isa.WasmTarget.WasmExecProfile.wasm_frame_adapter",
    );
    let (layout_name, _) = lean_wasm_private_layout(g, a[1])?;
    let pinned_digest = lean_canon_bytes(g, a[2])?;
    Ok((is_adapter_profile, layout_name, pinned_digest))
}

pub fn lean_wasm_launch_policy_digest(g: &ParsedExportGraph, eid: u64) -> Result<Vec<u8>, String> {
    let a = sp_eq(
        g,
        eid,
        "WrelaTargets.Isa.WasmTarget.defaultWasmtimeLaunchPolicy",
        1,
    )?;
    lean_canon_bytes(g, a[0])
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::comparator::inspect::ExprNode;

    fn add_name(g: &mut ParsedExportGraph, id: u64, segs: &[&str]) {
        g.names
            .insert(id, segs.iter().map(|s| (*s).to_string()).collect());
    }

    fn add_expr(g: &mut ParsedExportGraph, next: &mut u64, kind: ExprKind) -> u64 {
        let id = *next;
        *next += 1;
        g.exprs.insert(
            id,
            ExprNode {
                kind,
                ..ExprNode::default()
            },
        );
        id
    }

    fn mk_app(g: &mut ParsedExportGraph, next: &mut u64, f: u64, a: u64) -> u64 {
        add_expr(g, next, ExprKind::App(f, a))
    }

    fn mk_bv32(g: &mut ParsedExportGraph, next: &mut u64, c_bv: u64, w: u32) -> u64 {
        let n32 = add_expr(g, next, ExprKind::NatLit("32".into()));
        let nv = add_expr(g, next, ExprKind::NatLit(w.to_string()));
        let a1 = mk_app(g, next, c_bv, n32);
        mk_app(g, next, a1, nv)
    }

    #[test]
    fn lean_words_list_decodes_150_word_expand_list_lit_let_chain() {
        let mut g = ParsedExportGraph::default();
        add_name(&mut g, 1, &["List", "nil"]);
        add_name(&mut g, 2, &["List", "cons"]);
        add_name(&mut g, 3, &["BitVec", "ofNat"]);
        add_name(&mut g, 4, &["BitVec"]);
        let mut next = 10u64;
        let c_nil = add_expr(&mut g, &mut next, ExprKind::Const(1));
        let c_cons = add_expr(&mut g, &mut next, ExprKind::Const(2));
        let c_bv_of = add_expr(&mut g, &mut next, ExprKind::Const(3));
        let c_ty = add_expr(&mut g, &mut next, ExprKind::Const(4));

        let words: Vec<u32> = (0u32..150).map(|i| 0x0000_0013 + (i << 7)).collect();
        let chunks: Vec<&[u32]> = words.chunks(32).collect();
        let build_chunk =
            |g: &mut ParsedExportGraph, next: &mut u64, chunk: &[u32], tail: u64| -> u64 {
                let mut cur = tail;
                for &w in chunk.iter().rev() {
                    let elem = mk_bv32(g, next, c_bv_of, w);
                    let f1 = mk_app(g, next, c_cons, c_ty);
                    let f2 = mk_app(g, next, f1, elem);
                    cur = mk_app(g, next, f2, cur);
                }
                cur
            };

        let nil_expr = mk_app(&mut g, &mut next, c_nil, c_ty);
        let mut acc = build_chunk(&mut g, &mut next, chunks[chunks.len() - 1], nil_expr);
        for chunk in chunks[..chunks.len() - 1].iter().rev() {
            let bvar0 = add_expr(&mut g, &mut next, ExprKind::Bvar(0));
            let body = build_chunk(&mut g, &mut next, chunk, bvar0);
            acc = add_expr(&mut g, &mut next, ExprKind::Let(acc, body));
        }

        let decoded = lean_words_list(&g, acc).expect("150-word Let-split list must decode");
        assert_eq!(decoded, words);
    }

    #[test]
    fn lean_list_rejects_happend_mk_constraint_drop_exploit() {
        let mut g = ParsedExportGraph::default();
        add_name(&mut g, 1, &["HAppend", "hAppend"]);
        add_name(&mut g, 2, &["HAppend", "mk"]);
        add_name(&mut g, 3, &["List", "nil"]);
        add_name(&mut g, 4, &["List", "cons"]);
        add_name(&mut g, 5, &["Prod", "mk"]);
        add_name(&mut g, 6, &["List"]);
        add_name(&mut g, 7, &["String"]);
        let mut next = 10u64;
        let c_happend = add_expr(&mut g, &mut next, ExprKind::Const(1));
        let c_happend_mk = add_expr(&mut g, &mut next, ExprKind::Const(2));
        let c_nil = add_expr(&mut g, &mut next, ExprKind::Const(3));
        let c_cons = add_expr(&mut g, &mut next, ExprKind::Const(4));
        let c_prod = add_expr(&mut g, &mut next, ExprKind::Const(5));
        let c_ty = add_expr(&mut g, &mut next, ExprKind::Const(6));
        let c_str = add_expr(&mut g, &mut next, ExprKind::Const(7));

        let nil_e = mk_app(&mut g, &mut next, c_nil, c_ty);
        let k_s = add_expr(&mut g, &mut next, ExprKind::StrLit("max_code_words".into()));
        let v_s = add_expr(&mut g, &mut next, ExprKind::StrLit("1".into()));
        let p1 = mk_app(&mut g, &mut next, c_prod, c_str);
        let p2 = mk_app(&mut g, &mut next, p1, c_str);
        let p3 = mk_app(&mut g, &mut next, p2, k_s);
        let kv = mk_app(&mut g, &mut next, p3, v_s);
        let l1 = mk_app(&mut g, &mut next, c_cons, c_ty);
        let l2 = mk_app(&mut g, &mut next, l1, kv);
        let single = mk_app(&mut g, &mut next, l2, nil_e);

        // Forged typeclass instance: HAppend.mk (fun _ _ => [])
        let fake_fn = add_expr(&mut g, &mut next, ExprKind::Other);
        let fake_inst = mk_app(&mut g, &mut next, c_happend_mk, fake_fn);

        // @HAppend.hAppend T T T (HAppend.mk (fun _ _ => [])) [("max_code_words", "1")] []
        let mut h = mk_app(&mut g, &mut next, c_happend, c_ty);
        h = mk_app(&mut g, &mut next, h, c_ty);
        h = mk_app(&mut g, &mut next, h, c_ty);
        h = mk_app(&mut g, &mut next, h, fake_inst);
        h = mk_app(&mut g, &mut next, h, single);
        h = mk_app(&mut g, &mut next, h, nil_e);

        let err = lean_list(&g, h).expect_err("HAppend.hAppend MUST be rejected fail-closed");
        assert!(
            err.contains("HAppend.hAppend"),
            "expected HAppend.hAppend rejection, got: {err}"
        );
    }

    #[test]
    fn lean_i64_rejects_forged_ofnat_mk_under_neg_and_accepts_canonical() {
        let mut g = ParsedExportGraph::default();
        add_name(&mut g, 1, &["Neg", "neg"]);
        add_name(&mut g, 2, &["Int"]);
        add_name(&mut g, 3, &["Int", "instNegInt"]);
        add_name(&mut g, 4, &["OfNat", "ofNat"]);
        add_name(&mut g, 5, &["OfNat", "mk"]);
        add_name(&mut g, 6, &["instOfNat"]);
        let mut next = 10u64;
        let c_neg = add_expr(&mut g, &mut next, ExprKind::Const(1));
        let c_int = add_expr(&mut g, &mut next, ExprKind::Const(2));
        let c_inst_neg = add_expr(&mut g, &mut next, ExprKind::Const(3));
        let c_ofnat = add_expr(&mut g, &mut next, ExprKind::Const(4));
        let c_ofnat_mk = add_expr(&mut g, &mut next, ExprKind::Const(5));
        let c_inst_ofnat = add_expr(&mut g, &mut next, ExprKind::Const(6));

        let n5 = add_expr(&mut g, &mut next, ExprKind::NatLit("5".into()));
        let n0 = add_expr(&mut g, &mut next, ExprKind::NatLit("0".into()));

        // Forged: Neg.neg Int Int.instNegInt (@OfNat.ofNat Int 5 (OfNat.mk 0))
        let forged_inst = mk_app(&mut g, &mut next, c_ofnat_mk, n0);
        let f1 = mk_app(&mut g, &mut next, c_ofnat, c_int);
        let f2 = mk_app(&mut g, &mut next, f1, n5);
        let forged_inner = mk_app(&mut g, &mut next, f2, forged_inst);
        let n1 = mk_app(&mut g, &mut next, c_neg, c_int);
        let n2 = mk_app(&mut g, &mut next, n1, c_inst_neg);
        let forged_neg = mk_app(&mut g, &mut next, n2, forged_inner);

        let err = lean_i64(&g, forged_neg)
            .expect_err("Neg.neg (@OfNat.ofNat Int 5 (OfNat.mk 0)) MUST be rejected");
        assert!(
            err.contains("instOfNat"),
            "expected instOfNat rejection, got: {err}"
        );

        // Mismatched canonical instance: Neg.neg (@OfNat.ofNat Int 5 (instOfNat 0))
        let bad_canon_inst = mk_app(&mut g, &mut next, c_inst_ofnat, n0);
        let m1 = mk_app(&mut g, &mut next, c_ofnat, c_int);
        let m2 = mk_app(&mut g, &mut next, m1, n5);
        let m_inner = mk_app(&mut g, &mut next, m2, bad_canon_inst);
        let m_neg = mk_app(&mut g, &mut next, n2, m_inner);
        assert!(lean_i64(&g, m_neg).is_err());

        // Canonical valid: Neg.neg Int Int.instNegInt (@OfNat.ofNat Int 5 (instOfNat 5)) -> -5
        let good_inst = mk_app(&mut g, &mut next, c_inst_ofnat, n5);
        let g1 = mk_app(&mut g, &mut next, c_ofnat, c_int);
        let g2 = mk_app(&mut g, &mut next, g1, n5);
        let g_inner = mk_app(&mut g, &mut next, g2, good_inst);
        let good_neg = mk_app(&mut g, &mut next, n2, g_inner);
        assert_eq!(lean_i64(&g, good_neg).unwrap(), -5);

        // Canonical valid i64::MIN: Neg.neg (@OfNat.ofNat Int 9223372036854775808 (instOfNat 9223372036854775808))
        let nmin = add_expr(
            &mut g,
            &mut next,
            ExprKind::NatLit(((i64::MAX as u64) + 1).to_string()),
        );
        let min_inst = mk_app(&mut g, &mut next, c_inst_ofnat, nmin);
        let mn1 = mk_app(&mut g, &mut next, c_ofnat, c_int);
        let mn2 = mk_app(&mut g, &mut next, mn1, nmin);
        let mn_inner = mk_app(&mut g, &mut next, mn2, min_inst);
        let min_neg = mk_app(&mut g, &mut next, n2, mn_inner);
        assert_eq!(lean_i64(&g, min_neg).unwrap(), i64::MIN);
    }

    #[test]
    fn lean_list_rejects_32_level_let_list_append_dag_bomb_fast() {
        let mut g = ParsedExportGraph::default();
        add_name(&mut g, 1, &["List", "nil"]);
        add_name(&mut g, 2, &["List", "append"]);
        add_name(&mut g, 3, &["Nat"]);
        let mut next = 10u64;
        let c_nil = add_expr(&mut g, &mut next, ExprKind::Const(1));
        let c_append = add_expr(&mut g, &mut next, ExprKind::Const(2));
        let c_ty = add_expr(&mut g, &mut next, ExprKind::Const(3));

        // Build: let x0 := []; let x1 := List.append x0 x0; ...; let x32 := List.append x31 x31; x32
        // (2^32 visits if unbounded, with 0 list elements!)
        let bvar0 = add_expr(&mut g, &mut next, ExprKind::Bvar(0));
        let mut body = bvar0;
        for _ in 0..32 {
            let b0 = add_expr(&mut g, &mut next, ExprKind::Bvar(0));
            let a1 = mk_app(&mut g, &mut next, c_append, c_ty);
            let a2 = mk_app(&mut g, &mut next, a1, b0);
            let val = mk_app(&mut g, &mut next, a2, b0);
            body = add_expr(&mut g, &mut next, ExprKind::Let(val, body));
        }
        let nil_e = mk_app(&mut g, &mut next, c_nil, c_ty);
        let bomb = add_expr(&mut g, &mut next, ExprKind::Let(nil_e, body));

        let t0 = std::time::Instant::now();
        let err = lean_list(&g, bomb)
            .expect_err("32-level Let + List.append DAG bomb MUST fail closed on budget");
        let elapsed = t0.elapsed();
        assert!(
            elapsed < std::time::Duration::from_secs(1),
            "DAG bomb took too long ({elapsed:?})"
        );
        assert!(
            err.contains("step limit") || err.contains("budget") || err.contains("LetArena"),
            "expected budget exhaustion error, got: {err}"
        );
    }

    #[test]
    fn lean_nat_rejects_deep_succ_chain_iteratively_without_stack_overflow() {
        let mut g = ParsedExportGraph::default();
        add_name(&mut g, 1, &["Nat", "zero"]);
        add_name(&mut g, 2, &["Nat", "succ"]);
        let mut next = 10u64;
        let mut cur = add_expr(&mut g, &mut next, ExprKind::Const(1));
        let c_succ = add_expr(&mut g, &mut next, ExprKind::Const(2));
        for _ in 0..20_000 {
            cur = mk_app(&mut g, &mut next, c_succ, cur);
        }
        let err1 = lean_nat(&g, cur).expect_err("20k Nat.succ chain MUST fail closed");
        assert!(err1.contains("Nat decoding step limit"), "got: {err1}");
        let mut arena = LetArena::default();
        let err2 =
            lean_nat_env(&mut arena, &g, cur, 0).expect_err("20k Nat.succ chain MUST fail closed");
        assert!(err2.contains("Nat decoding step limit"), "got: {err2}");
    }
}
