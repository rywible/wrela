//! Tier 0A Canonical Spec-to-Challenge Binding (`spec_bind.rs`).
//! Private to `wrela-admit` (`main.rs` only, never in `lib.rs`). Strictly binds verified
//! `canon_roundtrip.rs` canonical ASTs and authored elaboration inputs to `Challenge.ndjson`.
//!
//! Supports Lean 4's `expandListLit` `ExprKind::Let` + `ExprKind::Bvar` splitting and
//! `List.append` / `HAppend.hAppend` in strict O(N) time with an explicit work stack.

use crate::comparator::inspect::{
    ExprKind, ParsedExportGraph, expr_is_const, expr_spine, unwrap_mdata,
};
const CANON_PFX: &str = "WrelaCore.Core.Canonical.";
const MAX_LIST_DECODE: usize = 65_536;
const MAX_LET_STEPS: usize = 4_096;

/// Persistent parent-pointer environment for O(1) `ExprKind::Let` / `ExprKind::Bvar`
/// resolution across Lean 4's `expandListLit` (>= 32-element list literal splitting).
#[derive(Default)]
struct LetArena {
    /// Each entry `(val_eid, val_ctx, parent_ctx)`; `ctx == 0` is the empty environment.
    entries: Vec<(u64, usize, usize)>,
}

impl LetArena {
    fn push(&mut self, val_eid: u64, ctx: usize) -> usize {
        self.entries.push((val_eid, ctx, ctx));
        self.entries.len()
    }

    fn lookup_bvar(&self, mut ctx: usize, mut idx: u64) -> Result<(u64, usize), String> {
        while ctx > 0 {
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
            eid = unwrap_mdata(g, eid).ok_or("bad mdata")?;
            match g.exprs.get(&eid).ok_or("missing expr")?.kind {
                ExprKind::Let(val, body) => {
                    ctx = self.push(val, ctx);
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

/// Decodes a Lean `List` expression in O(N), transparently unwrapping `ExprKind::Let` /
/// `ExprKind::Bvar` chunks emitted by Lean 4's `expandListLit` (>= 32 elements) as well as
/// `List.append` and `HAppend.hAppend`.
fn lean_list_with_env(
    arena: &mut LetArena,
    g: &ParsedExportGraph,
    root_eid: u64,
    root_ctx: usize,
    max_len: usize,
) -> Result<Vec<(u64, usize)>, String> {
    let mut out = Vec::new();
    let mut stack = vec![(root_eid, root_ctx)];
    while let Some((mut eid, mut ctx)) = stack.pop() {
        loop {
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
            } else if seg_eq(&s, "HAppend.hAppend") && a.len() == 6 {
                stack.push(a[5]);
                eid = a[4].0;
                ctx = a[4].1;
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
fn lean_nat(g: &ParsedExportGraph, eid: u64) -> Result<u64, String> {
    let u = unwrap_mdata(g, eid).ok_or("bad mdata")?;
    if let ExprKind::NatLit(s) = &g.exprs.get(&u).ok_or("missing expr")?.kind {
        return s.parse::<u64>().map_err(|_| "nat overflow".into());
    }
    let (s, a) = sp_any(g, u)?;
    if seg_eq(&s, "Nat.zero") && a.is_empty() {
        Ok(0)
    } else if seg_eq(&s, "Nat.succ") && a.len() == 1 {
        lean_nat(g, a[0])?
            .checked_add(1)
            .ok_or_else(|| "nat ovf".into())
    } else if seg_eq(&s, "OfNat.ofNat") && a.len() == 3 && expr_is_const(g, a[0], "Nat") {
        let n = lean_nat(g, a[1])?;
        let ia = sp_eq(g, a[2], "instOfNatNat", 1)?;
        if lean_nat(g, ia[0])? != n {
            return Err("instOfNatNat mismatch".into());
        }
        Ok(n)
    } else {
        Err(format!("invalid Nat term '{}'", s.join(".")))
    }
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
            lean_nat(g, ia[1])?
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
    let mut arena = LetArena::default();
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
    let (u, c) = arena.resolve(g, eid, ctx)?;
    if let ExprKind::NatLit(s) = &g.exprs.get(&u).ok_or("missing expr")?.kind {
        return s.parse::<u64>().map_err(|_| "nat overflow".into());
    }
    let (s, a) = arena.spine(g, u, c)?;
    if seg_eq(&s, "Nat.zero") && a.is_empty() {
        Ok(0)
    } else if seg_eq(&s, "Nat.succ") && a.len() == 1 {
        lean_nat_env(arena, g, a[0].0, a[0].1)?
            .checked_add(1)
            .ok_or_else(|| "nat ovf".into())
    } else if seg_eq(&s, "OfNat.ofNat") && a.len() == 3 {
        let (t0, _) = arena.resolve(g, a[0].0, a[0].1)?;
        if !expr_is_const(g, t0, "Nat") {
            return Err(format!("invalid Nat term '{}'", s.join(".")));
        }
        let n = lean_nat_env(arena, g, a[1].0, a[1].1)?;
        let (is, ia) = arena.spine(g, a[2].0, a[2].1)?;
        if !seg_eq(&is, "instOfNatNat") || ia.len() != 1 {
            return Err("instOfNatNat mismatch".into());
        }
        if lean_nat_env(arena, g, ia[0].0, ia[0].1)? != n {
            return Err("instOfNatNat mismatch".into());
        }
        Ok(n)
    } else {
        Err(format!("invalid Nat term '{}'", s.join(".")))
    }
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
    let mut arena = LetArena::default();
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
    let mut arena = LetArena::default();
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
}
