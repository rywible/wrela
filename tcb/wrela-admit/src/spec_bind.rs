//! Tier 0A Spec-to-Challenge & Wire Binding (`spec_bind.rs`).
//! Private to `wrela-admit` (`main.rs` only, never in `lib.rs`). Strictly binds verified
//! `lex_roundtrip.rs` specs (`WrelaSpec` for v2; `ExtSpec` + `DeployBudgetExtSpec` + `DomainHooks`
//! for v3) to `Challenge.ndjson`, K1 `--checker-wire-file`, and Stage-2 `--spec-wire-file`.

use crate::comparator::inspect::{
    ExprKind, ParsedExportGraph, expr_is_const, expr_spine, unwrap_mdata,
};
use crate::lex_roundtrip::{
    BClause, BlockM, Budget5, CExpr, CLVal, CStmt, CType, CompEnsM, DefM, DimM, EffM, EnumM, ExtM,
    HandM, HyperM, IndM, ParamM, StateM, StructM, TopAst, VItem, VerifiedSpec, VocabM, eval_u64,
    gcd, h, lower_bterms, nlog2, norm_rat, ty_bnds,
};
use std::collections::{HashMap, HashSet};
use wrela_admit::sha256::{Digest, Hasher};
const MAX_D: usize = 128;
const MAX_ARR: u64 = 1024;
const DEF_ENT: u64 = 16;
const EPFX: &str = "WrelaCore.Constitution.ExtendedSpec.";
const PHYS_VOCABS: &[&str] = &["OpticsPBR", "Acoustics", "CelStyle"];
const PHYS_BUILTINS: &[&str] = &[
    "unit_channel",
    "clamp_nonneg",
    "dot3",
    "energy_conserving_brdf",
    "lambert_radiance",
    "luminance",
    "kajiya_radiance_bound",
    "valid_cel_palette",
    "quantize_band",
    "is_silhouette_edge",
    "temporally_coherent",
    "cfl_stable",
    "courant_sq",
    "wave_1d_step",
    "passive_energy_bound",
];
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
fn lean_u64(g: &ParsedExportGraph, eid: u64) -> Result<u64, String> {
    let (s, a) = sp_any(g, eid)?;
    if seg_eq(&s, "BitVec.ofNat") && a.len() == 2 && lean_nat(g, a[0])? == 64 {
        lean_nat(g, a[1])
    } else if seg_eq(&s, "OfNat.ofNat") && a.len() == 3 {
        let bv = sp_eq(g, a[0], "BitVec", 1)?;
        if lean_nat(g, bv[0])? != 64 {
            return Err("non-64 BitVec".into());
        }
        let n = lean_nat(g, a[1])?;
        let ia = sp_eq(g, a[2], "BitVec.instOfNat", 2)?;
        if lean_nat(g, ia[0])? != 64 || lean_nat(g, ia[1])? != n {
            return Err("BitVec.instOfNat mismatch".into());
        }
        Ok(n)
    } else {
        Err(format!("invalid BitVec 64 term '{}'", s.join(".")))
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
fn lean_list(g: &ParsedExportGraph, mut eid: u64) -> Result<Vec<u64>, String> {
    let (mut out, mut n) = (Vec::new(), 0usize);
    loop {
        n += 1;
        if n > 4096 {
            return Err("list too long".into());
        }
        let (s, a) = sp_any(g, eid)?;
        if seg_eq(&s, "List.nil") && a.len() == 1 {
            return Ok(out);
        } else if seg_eq(&s, "List.cons") && a.len() == 3 {
            out.push(a[1]);
            eid = a[2];
        } else {
            return Err(format!("expected List, got '{}'", s.join(".")));
        }
    }
}
fn lean_opt(g: &ParsedExportGraph, eid: u64) -> Result<Option<u64>, String> {
    let (s, a) = sp_any(g, eid)?;
    if seg_eq(&s, "Option.none") && a.len() == 1 {
        Ok(None)
    } else if seg_eq(&s, "Option.some") && a.len() == 2 {
        Ok(Some(a[1]))
    } else {
        Err("expected Option".into())
    }
}
fn lean_prod(g: &ParsedExportGraph, eid: u64) -> Result<(u64, u64), String> {
    let a = sp_eq(g, eid, "Prod.mk", 4)?;
    Ok((a[2], a[3]))
}
fn lean_bud5(g: &ParsedExportGraph, eid: u64) -> Result<Budget5, String> {
    let a = sp_eq(g, eid, "WrelaCore.Semantics.BudgetExpr.mk", 5)?;
    Ok(Budget5 {
        ln: lean_nat(g, a[0])?,
        ld: lean_nat(g, a[1])?,
        lm: lean_nat(g, a[2])?,
        qm: lean_nat(g, a[3])?,
        cv: lean_nat(g, a[4])?,
    })
}
fn lean_tie(g: &ParsedExportGraph, eid: u64) -> Result<u64, String> {
    if expr_is_const(g, eid, "WrelaCore.Semantics.TiePolicy.any") {
        Ok(0)
    } else if expr_is_const(g, eid, "WrelaCore.Semantics.TiePolicy.smallest") {
        Ok(1)
    } else if expr_is_const(g, eid, "WrelaCore.Semantics.TiePolicy.largest") {
        Ok(2)
    } else {
        Err("expected TiePolicy".into())
    }
}
// 2. v2 `WrelaSpec` Canonical Wire Lowering & Lean Challenge Verification
#[derive(Clone, Copy, PartialEq, Eq)]
enum V2Ty {
    U64,
    Bool,
    Unit,
    Bitset(u64),
    Arr(u64, u64),
}
fn res_dim(d: &DimM, pm: &HashMap<String, u64>) -> Result<u64, String> {
    match d {
        DimM::Lit(v) => Ok(*v),
        DimM::Param(s) => pm
            .get(s)
            .copied()
            .ok_or_else(|| format!("unbound dim '{s}'")),
    }
}
fn res_v2_ty(t: &CType, pm: &HashMap<String, u64>) -> Result<V2Ty, String> {
    match t {
        CType::U64 => Ok(V2Ty::U64),
        CType::Bool => Ok(V2Ty::Bool),
        CType::Unit => Ok(V2Ty::Unit),
        CType::Bitset(d) => Ok(V2Ty::Bitset(res_dim(d, pm)?)),
        CType::Array(e, lo, hi) if matches!(**e, CType::U64) => {
            Ok(V2Ty::Arr(res_dim(lo, pm)?, res_dim(hi, pm)?))
        }
        _ => Err("non-v2 type".into()),
    }
}
fn eval_v2_bool(e: &CExpr<String>, pm: &HashMap<Digest, u64>) -> Option<bool> {
    match e {
        CExpr::Bool(b) => Some(*b),
        CExpr::Un(b'!', x) => Some(!eval_v2_bool(x, pm)?),
        CExpr::Bin(op @ 0..=3, l, r) => {
            let (a, b) = (eval_v2_bool(l, pm)?, eval_v2_bool(r, pm)?);
            Some(match op {
                0 => a == b,
                1 => !a || b,
                2 => a || b,
                _ => a && b,
            })
        }
        CExpr::Bin(op @ 4..=9, l, r) => {
            let (a, b) = (eval_u64(l, pm)?, eval_u64(r, pm)?);
            Some(match op {
                4 => a == b,
                5 => a != b,
                6 => a < b,
                7 => a <= b,
                8 => a > b,
                _ => a >= b,
            })
        }
        _ => None,
    }
}
type V2ChInfo = (HashMap<String, u64>, HashMap<String, (usize, V2Ty)>);
type V2MachRes = (HashMap<String, u64>, Vec<(String, V2Ty)>);
type HEntry = (String, Digest, u8);
type ExtPRes = (
    Vec<HEntry>,
    HashMap<String, u64>,
    HashMap<Digest, u64>,
    HashMap<String, CType>,
);
enum V2Ctx<'a> {
    Pure {
        arrs: &'a HashMap<String, usize>,
        sc: &'a HashMap<String, (usize, V2Ty)>,
        out_n: &'a str,
        out_t: V2Ty,
        out_w: usize,
    },
    Mach {
        cs: &'a HashMap<String, u64>,
        fs: &'a HashMap<String, (usize, V2Ty)>,
        sc: &'a HashMap<String, (usize, V2Ty)>,
    },
    Comp {
        ch: &'a HashMap<String, V2ChInfo>,
    },
}
fn v2_bv(n: &str, bv: &[(String, V2Ty)]) -> Option<(usize, V2Ty)> {
    bv.iter()
        .rev()
        .enumerate()
        .find_map(|(d, (k, t))| (k == n).then_some((d, *t)))
}
fn v2_ty(e: &CExpr<String>, c: &V2Ctx<'_>, bv: &[(String, V2Ty)]) -> V2Ty {
    match e {
        CExpr::Bool(_) | CExpr::Un(b'!', _) | CExpr::Quant(..) | CExpr::Bin(0..=9, ..) => {
            V2Ty::Bool
        }
        CExpr::Unit => V2Ty::Unit,
        CExpr::Call(n, _) if n == "bit" => V2Ty::Bool,
        CExpr::Call(n, a) if (n == "set_bit" || n == "clear_bit") && !a.is_empty() => {
            v2_ty(&a[0], c, bv)
        }
        CExpr::Ite(_, t, _) => v2_ty(t, c, bv),
        CExpr::Let(v, val, b) => {
            let mut t = bv.to_vec();
            t.push((v.clone(), v2_ty(val, c, bv)));
            v2_ty(b, c, &t)
        }
        CExpr::Var(n) => v2_bv(n, bv).map(|(_, t)| t).unwrap_or_else(|| match c {
            V2Ctx::Pure {
                sc, out_n, out_t, ..
            } => {
                if n == *out_n {
                    *out_t
                } else {
                    sc.get(n).map_or(V2Ty::U64, |x| x.1)
                }
            }
            V2Ctx::Mach { fs, sc, .. } => {
                sc.get(n).or_else(|| fs.get(n)).map_or(V2Ty::U64, |x| x.1)
            }
            V2Ctx::Comp { .. } => V2Ty::U64,
        }),
        CExpr::Call(n, a) if n == "old" && a.len() == 1 => match (&a[0], c) {
            (CExpr::Var(v), V2Ctx::Mach { fs, .. }) => fs.get(v).map_or(V2Ty::U64, |x| x.1),
            (CExpr::Field(b, f), V2Ctx::Comp { ch }) => {
                if let CExpr::Var(al) = &**b {
                    ch.get(al)
                        .and_then(|x| x.1.get(f))
                        .map_or(V2Ty::U64, |x| x.1)
                } else {
                    V2Ty::U64
                }
            }
            _ => V2Ty::U64,
        },
        CExpr::Field(b, f) => {
            if let (CExpr::Var(al), V2Ctx::Comp { ch }) = (&**b, c) {
                ch.get(al)
                    .and_then(|x| x.1.get(f))
                    .map_or(V2Ty::U64, |x| x.1)
            } else {
                V2Ty::U64
            }
        }
        _ => V2Ty::U64,
    }
}
fn w_out_tree(o: &mut Vec<u64>, bv: usize, lo: usize, hi: usize) {
    if lo + 1 == hi {
        o.extend([4, lo as u64]);
        return;
    }
    let m = lo + (hi - lo) / 2;
    o.extend([13, 2, 2, 7, bv as u64, 0, m as u64]);
    w_out_tree(o, bv, lo, m);
    w_out_tree(o, bv, m, hi);
}
fn w_dyn_out(
    o: &mut Vec<u64>,
    ow: usize,
    ix: &CExpr<String>,
    c: &V2Ctx<'_>,
    bv: &mut Vec<(String, V2Ty)>,
) {
    let mut tmp = Vec::new();
    w_expr(&mut tmp, ix, c, bv);
    if tmp.len() == 2 && tmp[0] == 0 {
        o.extend(if (tmp[1] as usize) < ow {
            [4, tmp[1]]
        } else {
            [0, 0]
        });
    } else if tmp.len() == 2 && tmp[0] == 7 {
        let d = tmp[1] as usize;
        o.extend([13, 2, 2, 7, d as u64, 0, ow as u64]);
        w_out_tree(o, d, 0, ow);
        o.extend([0, 0]);
    } else {
        o.push(14);
        o.extend(tmp);
        o.extend([13, 2, 2, 7, 0, 0, ow as u64]);
        w_out_tree(o, 0, 0, ow);
        o.extend([0, 0]);
    }
}
fn w_expr(o: &mut Vec<u64>, e: &CExpr<String>, c: &V2Ctx<'_>, bv: &mut Vec<(String, V2Ty)>) {
    match e {
        CExpr::Int(v) => o.extend([0, *v]),
        CExpr::Bool(b) => o.extend([0, u64::from(*b)]),
        CExpr::Unit => o.extend([0, 0]),
        CExpr::Var(n) => {
            if let Some((d, _)) = v2_bv(n, bv) {
                o.extend([7, d as u64]);
                return;
            }
            match c {
                V2Ctx::Pure { sc, out_n, .. } => {
                    if n == *out_n {
                        o.extend([4, 0]);
                    } else if let Some(&(i, _)) = sc.get(n) {
                        o.extend([1, i as u64]);
                    } else {
                        o.extend([0, 0]);
                    }
                }
                V2Ctx::Mach { cs, fs, sc } => {
                    if let Some(&(i, _)) = sc.get(n) {
                        o.extend([1, i as u64]);
                    } else if let Some(&(fi, _)) = fs.get(n) {
                        o.extend([5, fi as u64, 0, 0]);
                    } else if let Some(&v) = cs.get(n) {
                        o.extend([0, v]);
                    } else {
                        o.extend([0, 0]);
                    }
                }
                V2Ctx::Comp { .. } => o.extend([0, 0]),
            }
        }
        CExpr::Field(b, f) => {
            if let (CExpr::Var(al), V2Ctx::Comp { ch }) = (&**b, c)
                && let Some((ps, fs)) = ch.get(al)
            {
                if let Some(&(fi, _)) = fs.get(f) {
                    o.extend([5, fi as u64, 0, 0]);
                    return;
                } else if let Some(&v) = ps.get(f) {
                    o.extend([0, v]);
                    return;
                }
            }
            o.extend([0, 0]);
        }
        CExpr::Index(b, ix) => match (&**b, c) {
            (
                CExpr::Var(a),
                V2Ctx::Pure {
                    arrs, out_n, out_w, ..
                },
            ) => {
                if let Some(&ai) = arrs.get(a) {
                    o.extend([3, ai as u64]);
                    w_expr(o, ix, c, bv);
                } else if a == out_n {
                    w_dyn_out(o, *out_w, ix, c, bv);
                } else {
                    o.extend([0, 0]);
                }
            }
            (CExpr::Var(a), V2Ctx::Mach { fs, .. }) => {
                if let Some(&(fi, _)) = fs.get(a) {
                    o.extend([5, fi as u64]);
                    w_expr(o, ix, c, bv);
                } else {
                    o.extend([0, 0]);
                }
            }
            (CExpr::Field(b2, f), V2Ctx::Comp { ch }) => {
                if let CExpr::Var(al) = &**b2
                    && let Some((_, fs)) = ch.get(al)
                    && let Some(&(fi, _)) = fs.get(f)
                {
                    o.extend([5, fi as u64]);
                    w_expr(o, ix, c, bv);
                } else {
                    o.extend([0, 0]);
                }
            }
            _ => o.extend([0, 0]),
        },
        CExpr::Call(n, a) => match (n.as_str(), a.as_slice()) {
            ("len", [CExpr::Var(v)]) => match c {
                V2Ctx::Pure {
                    arrs, out_n, out_w, ..
                } => {
                    if let Some(&ai) = arrs.get(v) {
                        o.extend([2, ai as u64]);
                    } else if v == out_n {
                        o.extend([0, *out_w as u64]);
                    } else {
                        o.extend([0, 0]);
                    }
                }
                V2Ctx::Mach { fs, .. } => {
                    if let Some(&(_, V2Ty::Arr(m, _))) = fs.get(v) {
                        o.extend([0, m]);
                    } else {
                        o.extend([0, 0]);
                    }
                }
                _ => o.extend([0, 0]),
            },
            ("old", [CExpr::Var(v)]) => {
                if let V2Ctx::Mach { fs, .. } = c
                    && let Some(&(fi, _)) = fs.get(v)
                {
                    o.extend([6, fi as u64, 0, 0]);
                } else {
                    o.extend([0, 0]);
                }
            }
            ("old", [CExpr::Index(b, ix)]) => match (&**b, c) {
                (CExpr::Var(v), V2Ctx::Mach { fs, .. }) => {
                    if let Some(&(fi, _)) = fs.get(v) {
                        o.extend([6, fi as u64]);
                        w_expr(o, ix, c, bv);
                    } else {
                        o.extend([0, 0]);
                    }
                }
                (CExpr::Field(b2, f), V2Ctx::Comp { ch }) => {
                    if let CExpr::Var(al) = &**b2
                        && let Some((_, fs)) = ch.get(al)
                        && let Some(&(fi, _)) = fs.get(f)
                    {
                        o.extend([6, fi as u64]);
                        w_expr(o, ix, c, bv);
                    } else {
                        o.extend([0, 0]);
                    }
                }
                _ => o.extend([0, 0]),
            },
            ("old", [CExpr::Field(b, f)]) => {
                if let (CExpr::Var(al), V2Ctx::Comp { ch }) = (&**b, c)
                    && let Some((_, fs)) = ch.get(al)
                    && let Some(&(fi, _)) = fs.get(f)
                {
                    o.extend([6, fi as u64, 0, 0]);
                } else {
                    o.extend([0, 0]);
                }
            }
            ("bit" | "set_bit" | "clear_bit", [x, y]) => {
                o.push(match n.as_str() {
                    "bit" => 9,
                    "set_bit" => 10,
                    _ => 11,
                });
                w_expr(o, x, c, bv);
                w_expr(o, y, c, bv);
            }
            ("popcount", [x]) => {
                o.push(12);
                w_expr(o, x, c, bv);
            }
            ("min" | "max", [x, y]) => {
                o.extend([8, if n == "min" { 10 } else { 11 }]);
                w_expr(o, x, c, bv);
                w_expr(o, y, c, bv);
            }
            ("sum", [CExpr::Var(v)]) => match c {
                V2Ctx::Pure {
                    arrs, out_n, out_w, ..
                } => {
                    if let Some(&ai) = arrs.get(v) {
                        o.extend([15, 0, 0, 2, ai as u64, 3, ai as u64, 7, 0]);
                    } else if v == out_n {
                        o.extend([15, 0, 0, 0, *out_w as u64, 13, 2, 2, 7, 0, 0, *out_w as u64]);
                        w_out_tree(o, 0, 0, *out_w);
                        o.extend([0, 0]);
                    } else {
                        o.extend([0, 0]);
                    }
                }
                V2Ctx::Mach { fs, .. } => {
                    if let Some(&(fi, V2Ty::Arr(m, _))) = fs.get(v) {
                        o.extend([15, 0, 0, 0, m, 5, fi as u64, 7, 0]);
                    } else {
                        o.extend([0, 0]);
                    }
                }
                _ => o.extend([0, 0]),
            },
            ("sum", [CExpr::Field(b, f)]) => {
                if let (CExpr::Var(al), V2Ctx::Comp { ch }) = (&**b, c)
                    && let Some((_, fs)) = ch.get(al)
                    && let Some(&(fi, V2Ty::Arr(m, _))) = fs.get(f)
                {
                    o.extend([15, 0, 0, 0, m, 5, fi as u64, 7, 0]);
                } else {
                    o.extend([0, 0]);
                }
            }
            _ => o.extend([0, 0]),
        },
        CExpr::Range(n, v, lo, hi, bd) => {
            o.push(if n == "sum" { 15 } else { 16 });
            w_expr(o, lo, c, bv);
            w_expr(o, hi, c, bv);
            bv.push((v.clone(), V2Ty::U64));
            if n == "sum" {
                w_expr(o, bd, c, bv);
            } else {
                w_pred(o, bd, c, bv);
            }
            bv.pop();
        }
        CExpr::Ite(cd, t, el) => {
            o.push(13);
            w_pred(o, cd, c, bv);
            w_expr(o, t, c, bv);
            w_expr(o, el, c, bv);
        }
        CExpr::Let(v, val, bd) => {
            let vt = v2_ty(val, c, bv);
            o.push(14);
            if vt == V2Ty::Bool {
                o.push(13);
                w_pred(o, val, c, bv);
                o.extend([0, 1, 0, 0]);
            } else {
                w_expr(o, val, c, bv);
            }
            bv.push((v.clone(), vt));
            w_expr(o, bd, c, bv);
            bv.pop();
        }
        CExpr::Bin(op, l, r) => {
            if let Some(ao) = match op {
                15 => Some(0),
                16 => Some(1),
                17 => Some(2),
                18 => Some(3),
                19 => Some(4),
                12 => Some(5),
                10 => Some(6),
                11 => Some(7),
                13 => Some(8),
                14 => Some(9),
                _ => None,
            } {
                o.extend([8, ao]);
                w_expr(o, l, c, bv);
                w_expr(o, r, c, bv);
            } else {
                o.push(13);
                w_pred(o, e, c, bv);
                o.extend([0, 1, 0, 0]);
            }
        }
        CExpr::Un(b'!', _) | CExpr::Quant(..) => {
            o.push(13);
            w_pred(o, e, c, bv);
            o.extend([0, 1, 0, 0]);
        }
        _ => o.extend([0, 0]),
    }
}
fn w_pred(o: &mut Vec<u64>, e: &CExpr<String>, c: &V2Ctx<'_>, bv: &mut Vec<(String, V2Ty)>) {
    match e {
        CExpr::Bool(b) => o.push(u64::from(!*b)),
        CExpr::Un(b'!', x) => {
            o.push(3);
            w_pred(o, x, c, bv);
        }
        CExpr::Call(n, a) if n == "bit" && a.len() == 2 => {
            o.extend([2, 0, 9]);
            w_expr(o, &a[0], c, bv);
            w_expr(o, &a[1], c, bv);
            o.extend([0, 1]);
        }
        CExpr::Quant(fa, v, lo, hi, bd) => {
            o.push(if *fa { 8 } else { 9 });
            w_expr(o, lo, c, bv);
            w_expr(o, hi, c, bv);
            bv.push((v.clone(), V2Ty::U64));
            w_pred(o, bd, c, bv);
            bv.pop();
        }
        CExpr::Let(v, val, bd) => {
            let vt = v2_ty(val, c, bv);
            o.push(10);
            if vt == V2Ty::Bool {
                o.push(13);
                w_pred(o, val, c, bv);
                o.extend([0, 1, 0, 0]);
            } else {
                w_expr(o, val, c, bv);
            }
            bv.push((v.clone(), vt));
            w_pred(o, bd, c, bv);
            bv.pop();
        }
        CExpr::Ite(cd, t, el) => {
            o.extend([10, 13]);
            w_pred(o, cd, c, bv);
            o.extend([0, 1, 0, 0, 5, 4, 2, 0, 7, 0, 0, 1]);
            bv.push((String::new(), V2Ty::Bool));
            w_pred(o, t, c, bv);
            o.extend([4, 2, 0, 7, 0, 0, 0]);
            w_pred(o, el, c, bv);
            bv.pop();
        }
        CExpr::Bin(op, l, r) => match op {
            0..=3 => {
                o.push(match op {
                    3 => 4,
                    2 => 5,
                    1 => 6,
                    _ => 7,
                });
                w_pred(o, l, c, bv);
                w_pred(o, r, c, bv);
            }
            4 | 5 if v2_ty(l, c, bv) == V2Ty::Bool => {
                if *op == 5 {
                    o.push(3);
                }
                o.push(7);
                w_pred(o, l, c, bv);
                w_pred(o, r, c, bv);
            }
            4..=9 => {
                o.extend([2, (*op - 4) as u64]);
                w_expr(o, l, c, bv);
                w_expr(o, r, c, bv);
            }
            _ => {
                o.extend([2, 1]);
                w_expr(o, e, c, bv);
                o.extend([0, 0]);
            }
        },
        _ => {
            o.extend([2, 0]);
            w_expr(o, e, c, bv);
            o.extend([0, 1]);
        }
    }
}
fn push_b5(o: &mut Vec<u64>, b: Budget5) {
    o.extend([b.ln, b.ld, b.lm, b.qm, b.cv]);
}
fn lower_v2_mach(
    m: &BlockM,
    bud: Budget5,
    meff: u64,
    o: &mut Vec<u64>,
) -> Result<V2MachRes, String> {
    let (mut ps, mut ph, mut fm, mut fvec) =
        (HashMap::new(), HashMap::new(), HashMap::new(), Vec::new());
    for p in &m.params {
        let v = p.u64_val.ok_or("v2 param")?;
        ps.insert(p.name.clone(), v);
        ph.insert(h(&p.name), v);
    }
    o.push(m.states.len() as u64);
    for (fi, st) in m.states.iter().enumerate() {
        let ty = res_v2_ty(&st.ty, &ps)?;
        let wc = match ty {
            V2Ty::U64 | V2Ty::Bool | V2Ty::Bitset(_) => 1,
            V2Ty::Arr(a, b) if a == b => a as usize,
            _ => return Err("v2 state ty".into()),
        };
        o.extend([wc as u64, u64::from(st.durable)]);
        if let Some(ref ie) = st.init {
            o.push(1);
            if let (V2Ty::Arr(..), CExpr::Arr(es)) = (ty, ie) {
                if es.len() != wc {
                    return Err("init len".into());
                }
                o.push(wc as u64);
                for x in es {
                    o.push(eval_u64(x, &ph).ok_or("init const")?);
                }
            } else {
                let w = if ty == V2Ty::Bool {
                    u64::from(eval_v2_bool(ie, &ph).ok_or("init bool")?)
                } else {
                    eval_u64(ie, &ph).ok_or("init u64")?
                };
                o.push(wc as u64);
                for _ in 0..wc {
                    o.push(w);
                }
            }
        } else {
            o.push(0);
        }
        fm.insert(st.name.clone(), (fi, ty));
        fvec.push((st.name.clone(), ty));
    }
    let ic = V2Ctx::Mach {
        cs: &ps,
        fs: &fm,
        sc: &HashMap::new(),
    };
    let (mut invs, mut bv) = (Vec::new(), Vec::new());
    for (fi, (_, ty)) in fvec.iter().enumerate() {
        if let V2Ty::Bitset(w) = *ty
            && w < 64
        {
            invs.push(vec![
                8, 0, w, 0, 64, 2, 0, 9, 5, fi as u64, 0, 0, 7, 0, 0, 0,
            ]);
        } else if *ty == V2Ty::Bool {
            invs.push(vec![2, 3, 5, fi as u64, 0, 0, 0, 1]);
        }
    }
    for inv in &m.invariants {
        let mut w = Vec::new();
        w_pred(&mut w, inv, &ic, &mut bv);
        invs.push(w);
    }
    o.push(invs.len() as u64);
    for w in invs {
        o.extend(w);
    }
    let mut em = HashMap::new();
    o.push(m.effects.len() as u64);
    for (i, ef) in m.effects.iter().enumerate() {
        let pts: Vec<_> = ef
            .params
            .iter()
            .map(|(_, t)| res_v2_ty(t, &ps))
            .collect::<Result<_, _>>()?;
        o.extend([i as u64, pts.len() as u64]);
        em.insert(ef.name.as_str(), (i as u64, pts));
    }
    o.push(m.handlers.len() as u64);
    for (ci, hm) in m.handlers.iter().enumerate() {
        let ok_t = res_v2_ty(&hm.ok_ty, &ps)?;
        let (mut sc, mut pre) = (HashMap::new(), Vec::new());
        for (pi, (pn, pt)) in hm.params.iter().enumerate() {
            let t = res_v2_ty(pt, &ps)?;
            sc.insert(pn.clone(), (pi, t));
            if t == V2Ty::Bool {
                pre.push(vec![2, 3, 1, pi as u64, 0, 1]);
            }
        }
        let hc = V2Ctx::Mach {
            cs: &ps,
            fs: &fm,
            sc: &sc,
        };
        let (mut pk, mut post, mut upds, mut ems, mut rep, mut bv) =
            (None, Vec::new(), Vec::new(), Vec::new(), None, Vec::new());
        for st in &hm.stmts {
            match st {
                CStmt::Req(e) => {
                    let mut w = Vec::new();
                    w_pred(&mut w, e, &hc, &mut bv);
                    if pk.is_none() {
                        pre.push(w);
                    } else {
                        post.push(w);
                    }
                }
                CStmt::Pick(v, lo, hi, pr, tie) => {
                    let mut w = vec![1];
                    w_expr(&mut w, lo, &hc, &mut bv);
                    w_expr(&mut w, hi, &hc, &mut bv);
                    bv.push((v.clone(), V2Ty::U64));
                    w_pred(&mut w, pr, &hc, &mut bv);
                    w.push(match tie.as_str() {
                        "smallest" => 1,
                        "largest" => 2,
                        _ => 0,
                    });
                    pk = Some(w);
                }
                CStmt::Next(lv, val) => {
                    let mut w = Vec::new();
                    match lv {
                        CLVal::Var(vn) => {
                            let &(fi, st_t) = fm.get(vn).ok_or("v2 next")?;
                            w.extend([fi as u64, 0, 0]);
                            if st_t == V2Ty::Bool {
                                w.push(13);
                                w_pred(&mut w, val, &hc, &mut bv);
                                w.extend([0, 1, 0, 0]);
                            } else {
                                w_expr(&mut w, val, &hc, &mut bv);
                            }
                        }
                        CLVal::Index(b, ix) => {
                            let CLVal::Var(vn) = &**b else {
                                return Err("v2 lval".into());
                            };
                            let &(fi, _) = fm.get(vn).ok_or("v2 next")?;
                            w.push(fi as u64);
                            w_expr(&mut w, ix, &hc, &mut bv);
                            w_expr(&mut w, val, &hc, &mut bv);
                        }
                        _ => return Err("v2 lval".into()),
                    }
                    upds.push(w);
                }
                CStmt::Emit(pt, args) => {
                    let (tag, pts) = em.get(pt.as_str()).ok_or("v2 emit")?;
                    if args.len() != pts.len() {
                        return Err("v2 emit arity".into());
                    }
                    let mut w = vec![*tag, args.len() as u64];
                    for (a, &et) in args.iter().zip(pts.iter()) {
                        if et == V2Ty::Bool {
                            w.push(13);
                            w_pred(&mut w, a, &hc, &mut bv);
                            w.extend([0, 1, 0, 0]);
                        } else {
                            w_expr(&mut w, a, &hc, &mut bv);
                        }
                    }
                    ems.push(w);
                }
                CStmt::ReplyOk(e) => {
                    let mut w = Vec::new();
                    match ok_t {
                        V2Ty::Unit => w.extend([0, 0]),
                        V2Ty::Bool => {
                            w.push(13);
                            w_pred(&mut w, e, &hc, &mut bv);
                            w.extend([0, 1, 0, 0]);
                        }
                        _ => w_expr(&mut w, e, &hc, &mut bv),
                    }
                    rep = Some(w);
                }
                _ => return Err("v2 stmt".into()),
            }
        }
        o.extend([ci as u64, hm.params.len() as u64, pre.len() as u64]);
        for w in pre {
            o.extend(w);
        }
        if let Some(p) = pk {
            o.extend(p);
        } else {
            o.push(0);
        }
        for ls in [post, upds, ems] {
            o.push(ls.len() as u64);
            for w in ls {
                o.extend(w);
            }
        }
        o.extend(rep.ok_or("missing reply")?);
    }
    o.push(meff);
    push_b5(o, bud);
    Ok((ps, fvec))
}
pub fn lower_v2_spec_wire(vs: &VerifiedSpec) -> Result<Vec<u64>, String> {
    if vs.is_v3 {
        return Err("v3+ spec cannot lower to v2 WrelaSpec wire".into());
    }
    let prim = [7u64, 4, 3]
        .into_iter()
        .find_map(|tg| vs.pf.blocks.iter().find(|b| b.tag == tg))
        .ok_or("no v2 spec")?;
    let mut o = Vec::new();
    match prim.tag {
        3 => {
            let (mut ab, mut am, mut sm, mut sc, ep, mut reqs) = (
                Vec::new(),
                HashMap::new(),
                HashMap::new(),
                0usize,
                HashMap::new(),
                Vec::new(),
            );
            for (n, t) in &prim.inputs {
                match res_v2_ty(t, &ep)? {
                    V2Ty::Arr(lo, hi) => {
                        am.insert(n.clone(), ab.len());
                        ab.push((lo, hi));
                    }
                    ty @ (V2Ty::U64 | V2Ty::Bool) => {
                        if ty == V2Ty::Bool {
                            reqs.push(vec![2, 3, 1, sc as u64, 0, 1]);
                        }
                        sm.insert(n.clone(), (sc, ty));
                        sc += 1;
                    }
                    _ => return Err("v2 pure in".into()),
                }
            }
            let (on, ot) = prim.outputs.first().ok_or("no output")?;
            let oty = res_v2_ty(ot, &ep)?;
            let (ow, oia) = match oty {
                V2Ty::U64 | V2Ty::Bool => (1, false),
                V2Ty::Arr(a, b) if a == b => (a as usize, true),
                _ => return Err("v2 pure out".into()),
            };
            let ctx = V2Ctx::Pure {
                arrs: &am,
                sc: &sm,
                out_n: on,
                out_t: oty,
                out_w: ow,
            };
            let mut bv = Vec::new();
            for r in &prim.requires {
                let mut w = Vec::new();
                w_pred(&mut w, r, &ctx, &mut bv);
                reqs.push(w);
            }
            let mut enss = Vec::new();
            if oty == V2Ty::Bool {
                enss.push(vec![2, 3, 4, 0, 0, 1]);
            }
            for e in &prim.ensures {
                let mut w = Vec::new();
                w_pred(&mut w, e, &ctx, &mut bv);
                enss.push(w);
            }
            o.extend([0, ab.len() as u64]);
            for (lo, hi) in ab {
                o.extend([lo, hi]);
            }
            o.extend([sc as u64, ow as u64, u64::from(oia), reqs.len() as u64]);
            for w in reqs {
                o.extend(w);
            }
            o.push(enss.len() as u64);
            for w in enss {
                o.extend(w);
            }
            o.push(match prim.tie.as_str() {
                "smallest_index" => 1,
                "largest_index" => 2,
                _ => 0,
            });
            push_b5(&mut o, vs.pbud);
        }
        4 => {
            o.push(1);
            lower_v2_mach(prim, vs.pbud, vs.peff, &mut o)?;
        }
        7 => {
            o.extend([2, prim.uses.len() as u64]);
            let mm: HashMap<&str, &BlockM> = vs
                .pf
                .blocks
                .iter()
                .filter(|b| b.tag == 4)
                .map(|b| (b.name.as_str(), b))
                .collect();
            let (mut al_i, mut ch_m, mut ch_env, mut gf) =
                (HashMap::new(), Vec::new(), HashMap::new(), 0usize);
            for (ci, (al, mn)) in prim.uses.iter().enumerate() {
                let m = mm.get(mn.as_str()).ok_or("unknown child")?;
                let (cb, ce) = vs.cbuds.get(ci).copied().ok_or("cbud")?;
                let (ps, fv) = lower_v2_mach(m, cb, ce, &mut o)?;
                let gmap: HashMap<_, _> = fv
                    .into_iter()
                    .enumerate()
                    .map(|(lf, (fnm, fty))| (fnm, (gf + lf, fty)))
                    .collect();
                gf += m.states.len();
                al_i.insert(al.as_str(), ci);
                ch_m.push(*m);
                ch_env.insert(al.clone(), (ps, gmap));
            }
            o.push(prim.routes.len() as u64);
            for r in &prim.routes {
                let (si, di) = (
                    *al_i.get(r.src_al.as_str()).ok_or("rsrc")?,
                    *al_i.get(r.dst_al.as_str()).ok_or("rdst")?,
                );
                let se = ch_m[si]
                    .effects
                    .iter()
                    .position(|e| e.name == r.src_eff)
                    .ok_or("reff")? as u64;
                let dh = ch_m[di]
                    .handlers
                    .iter()
                    .position(|h| h.name == r.dst_h)
                    .ok_or("rhnd")? as u64;
                o.extend([si as u64, se, di as u64, dh, r.dst_as.len() as u64]);
                for a in &r.dst_as {
                    o.push(r.src_ps.iter().position(|p| p == a).ok_or("rarg")? as u64);
                }
            }
            o.push(prim.exp_hands.len() as u64);
            for (ci, eh) in prim.exp_hands.iter().enumerate() {
                let di = *al_i.get(eh.dst_al.as_str()).ok_or("ehdst")?;
                let dh = ch_m[di]
                    .handlers
                    .iter()
                    .position(|h| h.name == eh.dst_h)
                    .ok_or("ehh")? as u64;
                o.extend([
                    ci as u64,
                    eh.params.len() as u64,
                    di as u64,
                    dh,
                    eh.dst_as.len() as u64,
                ]);
                for a in &eh.dst_as {
                    o.push(eh.params.iter().position(|(p, _)| p == a).ok_or("eharg")? as u64);
                }
            }
            o.push(prim.exp_effs.len() as u64);
            for (ei, ee) in prim.exp_effs.iter().enumerate() {
                let si = *al_i.get(ee.src_al.as_str()).ok_or("eesrc")?;
                let se = ch_m[si]
                    .effects
                    .iter()
                    .position(|e| e.name == ee.src_eff)
                    .ok_or("eeeff")? as u64;
                o.extend([si as u64, se, ei as u64]);
            }
            let cc = V2Ctx::Comp { ch: &ch_env };
            let mut bv = Vec::new();
            o.push(prim.invariants.len() as u64);
            for inv in &prim.invariants {
                w_pred(&mut o, inv, &cc, &mut bv);
            }
            o.extend([prim.max_hops.unwrap_or(8), vs.peff]);
            push_b5(&mut o, vs.pbud);
        }
        _ => return Err("unsupported v2 tag".into()),
    }
    Ok(o)
}
fn lean_wexpr(g: &ParsedExportGraph, eid: u64, o: &mut Vec<u64>, d: usize) -> Result<(), String> {
    if d > MAX_D {
        return Err("WExpr depth".into());
    }
    let (s, a) = sp_any(g, eid)?;
    let Some(v) = (s.len() == 4 && s[0] == "WrelaCore" && s[1] == "Semantics" && s[2] == "WExpr")
        .then_some(s[3].as_str())
    else {
        return Err(format!("expected WExpr, got {}", s.join(".")));
    };
    match (v, a.as_slice()) {
        ("lit", [x]) => o.extend([0, lean_u64(g, *x)?]),
        ("scalar" | "arrLen" | "outWord" | "bvar", [x]) => o.extend([
            match v {
                "scalar" => 1,
                "arrLen" => 2,
                "outWord" => 4,
                _ => 7,
            },
            lean_nat(g, *x)?,
        ]),
        ("arrElem" | "state" | "oldState", [i, e]) => {
            o.extend([
                match v {
                    "arrElem" => 3,
                    "state" => 5,
                    _ => 6,
                },
                lean_nat(g, *i)?,
            ]);
            lean_wexpr(g, *e, o, d + 1)?;
        }
        ("binOp", [op, l, r]) => {
            let (os, oa) = sp_any(g, *op)?;
            if !oa.is_empty() || os.len() != 4 || os[2] != "ArithOp" {
                return Err("ArithOp".into());
            }
            let k = match os[3].as_str() {
                "add" => 0,
                "sub" => 1,
                "mul" => 2,
                "div" => 3,
                "mod" => 4,
                "bitAnd" => 5,
                "bitOr" => 6,
                "bitXor" => 7,
                "shl" => 8,
                "shr" => 9,
                "min" => 10,
                "max" => 11,
                _ => return Err("ArithOp".into()),
            };
            o.extend([8, k]);
            lean_wexpr(g, *l, o, d + 1)?;
            lean_wexpr(g, *r, o, d + 1)?;
        }
        ("bit" | "setBit" | "clearBit" | "letIn", [x, y]) => {
            o.push(match v {
                "bit" => 9,
                "setBit" => 10,
                "clearBit" => 11,
                _ => 14,
            });
            lean_wexpr(g, *x, o, d + 1)?;
            lean_wexpr(g, *y, o, d + 1)?;
        }
        ("popcount", [x]) => {
            o.push(12);
            lean_wexpr(g, *x, o, d + 1)?;
        }
        ("ite", [c, t, e]) => {
            o.push(13);
            lean_wpred(g, *c, o, d + 1)?;
            lean_wexpr(g, *t, o, d + 1)?;
            lean_wexpr(g, *e, o, d + 1)?;
        }
        ("sumRange", [l, hi, b]) => {
            o.push(15);
            lean_wexpr(g, *l, o, d + 1)?;
            lean_wexpr(g, *hi, o, d + 1)?;
            lean_wexpr(g, *b, o, d + 1)?;
        }
        ("countRange", [l, hi, b]) => {
            o.push(16);
            lean_wexpr(g, *l, o, d + 1)?;
            lean_wexpr(g, *hi, o, d + 1)?;
            lean_wpred(g, *b, o, d + 1)?;
        }
        _ => return Err(format!("bad WExpr.{v}")),
    }
    Ok(())
}
fn lean_wpred(g: &ParsedExportGraph, eid: u64, o: &mut Vec<u64>, d: usize) -> Result<(), String> {
    if d > MAX_D {
        return Err("WPred depth".into());
    }
    let (s, a) = sp_any(g, eid)?;
    let Some(v) = (s.len() == 4 && s[0] == "WrelaCore" && s[1] == "Semantics" && s[2] == "WPred")
        .then_some(s[3].as_str())
    else {
        return Err(format!("expected WPred, got {}", s.join(".")));
    };
    match (v, a.as_slice()) {
        ("tt", []) => o.push(0),
        ("ff", []) => o.push(1),
        ("not", [p]) => {
            o.push(3);
            lean_wpred(g, *p, o, d + 1)?;
        }
        ("cmp", [op, l, r]) => {
            let (os, oa) = sp_any(g, *op)?;
            if !oa.is_empty() || os.len() != 4 || os[2] != "CmpOp" {
                return Err("CmpOp".into());
            }
            let k = match os[3].as_str() {
                "eq" => 0,
                "ne" => 1,
                "lt" => 2,
                "le" => 3,
                "gt" => 4,
                "ge" => 5,
                _ => return Err("CmpOp".into()),
            };
            o.extend([2, k]);
            lean_wexpr(g, *l, o, d + 1)?;
            lean_wexpr(g, *r, o, d + 1)?;
        }
        ("and" | "or" | "imp" | "iff", [p, q]) => {
            o.push(match v {
                "and" => 4,
                "or" => 5,
                "imp" => 6,
                _ => 7,
            });
            lean_wpred(g, *p, o, d + 1)?;
            lean_wpred(g, *q, o, d + 1)?;
        }
        ("forallR" | "existsR", [l, hi, b]) => {
            o.push(if v == "forallR" { 8 } else { 9 });
            lean_wexpr(g, *l, o, d + 1)?;
            lean_wexpr(g, *hi, o, d + 1)?;
            lean_wpred(g, *b, o, d + 1)?;
        }
        ("letIn", [v, b]) => {
            o.push(10);
            lean_wexpr(g, *v, o, d + 1)?;
            lean_wpred(g, *b, o, d + 1)?;
        }
        _ => return Err(format!("bad WPred.{v}")),
    }
    Ok(())
}
fn lean_wlist(
    g: &ParsedExportGraph,
    eid: u64,
    o: &mut Vec<u64>,
    mut f: impl FnMut(u64, &mut Vec<u64>) -> Result<(), String>,
) -> Result<(), String> {
    let l = lean_list(g, eid)?;
    o.push(l.len() as u64);
    for x in l {
        f(x, o)?;
    }
    Ok(())
}
fn lean_v2_mach(g: &ParsedExportGraph, eid: u64, o: &mut Vec<u64>) -> Result<(), String> {
    let a = sp_eq(g, eid, "WrelaCore.Semantics.MachineSpecDef.mk", 6)?;
    lean_wlist(g, a[0], o, |f, o| {
        let fa = sp_eq(g, f, "WrelaCore.Semantics.StateFieldSpec.mk", 3)?;
        o.extend([lean_nat(g, fa[0])?, u64::from(lean_bool(g, fa[1])?)]);
        if let Some(iw) = lean_opt(g, fa[2])? {
            o.push(1);
            lean_wlist(g, iw, o, |w, o| {
                o.push(lean_u64(g, w)?);
                Ok(())
            })?;
        } else {
            o.push(0);
        }
        Ok(())
    })?;
    lean_wlist(g, a[1], o, |x, o| lean_wpred(g, x, o, 0))?;
    lean_wlist(g, a[2], o, |e, o| {
        let ea = sp_eq(g, e, "WrelaCore.Semantics.EffectDecl.mk", 2)?;
        o.extend([lean_nat(g, ea[0])?, lean_nat(g, ea[1])?]);
        Ok(())
    })?;
    lean_wlist(g, a[3], o, |hm, o| {
        let ha = sp_eq(g, hm, "WrelaCore.Semantics.HandlerDef.mk", 8)?;
        o.extend([lean_nat(g, ha[0])?, lean_nat(g, ha[1])?]);
        lean_wlist(g, ha[2], o, |x, o| lean_wpred(g, x, o, 0))?;
        if let Some(pk) = lean_opt(g, ha[3])? {
            let pa = sp_eq(g, pk, "WrelaCore.Semantics.PickDef.mk", 4)?;
            o.push(1);
            lean_wexpr(g, pa[0], o, 0)?;
            lean_wexpr(g, pa[1], o, 0)?;
            lean_wpred(g, pa[2], o, 0)?;
            o.push(lean_tie(g, pa[3])?);
        } else {
            o.push(0);
        }
        lean_wlist(g, ha[4], o, |x, o| lean_wpred(g, x, o, 0))?;
        lean_wlist(g, ha[5], o, |u, o| {
            let ua = sp_eq(g, u, "WrelaCore.Semantics.StateUpdate.mk", 3)?;
            o.push(lean_nat(g, ua[0])?);
            lean_wexpr(g, ua[1], o, 0)?;
            lean_wexpr(g, ua[2], o, 0)
        })?;
        lean_wlist(g, ha[6], o, |e, o| {
            let ea = sp_eq(g, e, "WrelaCore.Semantics.EmitDef.mk", 2)?;
            o.push(lean_nat(g, ea[0])?);
            lean_wlist(g, ea[1], o, |x, o| lean_wexpr(g, x, o, 0))
        })?;
        lean_wexpr(g, ha[7], o, 0)
    })?;
    o.push(lean_nat(g, a[4])?);
    push_b5(o, lean_bud5(g, a[5])?);
    Ok(())
}
pub fn verify_v2_challenge_spec(
    g: &ParsedExportGraph,
    spec_eid: u64,
    vs: &VerifiedSpec,
) -> Result<(), String> {
    let exp = lower_v2_spec_wire(vs)?;
    let (s, a) = sp_any(g, spec_eid)?;
    let mut act = Vec::new();
    if seg_eq(&s, "WrelaCore.Semantics.WrelaSpec.pure") && a.len() == 1 {
        let pa = sp_eq(g, a[0], "WrelaCore.Semantics.PureSpecDef.mk", 8)?;
        act.push(0);
        lean_wlist(g, pa[0], &mut act, |x, o| {
            let ba = sp_eq(g, x, "WrelaCore.Semantics.ArrayBound.mk", 2)?;
            o.extend([lean_nat(g, ba[0])?, lean_nat(g, ba[1])?]);
            Ok(())
        })?;
        act.extend([
            lean_nat(g, pa[1])?,
            lean_nat(g, pa[2])?,
            u64::from(lean_bool(g, pa[3])?),
        ]);
        lean_wlist(g, pa[4], &mut act, |x, o| lean_wpred(g, x, o, 0))?;
        lean_wlist(g, pa[5], &mut act, |x, o| lean_wpred(g, x, o, 0))?;
        act.push(lean_tie(g, pa[6])?);
        push_b5(&mut act, lean_bud5(g, pa[7])?);
    } else if seg_eq(&s, "WrelaCore.Semantics.WrelaSpec.machine") && a.len() == 1 {
        act.push(1);
        lean_v2_mach(g, a[0], &mut act)?;
    } else if seg_eq(&s, "WrelaCore.Semantics.WrelaSpec.compose") && a.len() == 1 {
        let ca = sp_eq(g, a[0], "WrelaCore.Semantics.ComposeSpecDef.mk", 8)?;
        act.push(2);
        lean_wlist(g, ca[0], &mut act, |x, o| lean_v2_mach(g, x, o))?;
        for (i, mk) in [(1, "RouteEdge"), (2, "ExposedHandler")] {
            lean_wlist(g, ca[i], &mut act, |x, o| {
                let r = sp_eq(g, x, &format!("WrelaCore.Semantics.{mk}.mk"), 5)?;
                for &k in &r[..4] {
                    o.push(lean_nat(g, k)?);
                }
                lean_wlist(g, r[4], o, |m, o| {
                    o.push(lean_nat(g, m)?);
                    Ok(())
                })
            })?;
        }
        lean_wlist(g, ca[3], &mut act, |x, o| {
            let e = sp_eq(g, x, "WrelaCore.Semantics.ExposedEffect.mk", 3)?;
            for &k in &e {
                o.push(lean_nat(g, k)?);
            }
            Ok(())
        })?;
        lean_wlist(g, ca[4], &mut act, |x, o| lean_wpred(g, x, o, 0))?;
        act.extend([lean_nat(g, ca[5])?, lean_nat(g, ca[6])?]);
        push_b5(&mut act, lean_bud5(g, ca[7])?);
    } else {
        return Err(format!(
            "Challenge WrelaSpec term '{}' does not match --spec",
            s.join(".")
        ));
    }
    if act != exp {
        return Err("Challenge.lean WrelaSpec does not match verified --spec / --behavior-tlv / --deploy-tlv".into());
    }
    Ok(())
}
pub fn verify_lift_deploy_budget_empty(g: &ParsedExportGraph, dep_eid: u64) -> Result<(), String> {
    let a = sp_eq(g, dep_eid, "WrelaCore.Constitution.Lift.DeployBudget.mk", 2)?;
    if lean_opt(g, a[0])?.is_some() || lean_opt(g, a[1])?.is_some() {
        return Err(
            "lift DeployBudget must be { maxStepsPerChunk := none, expectedBound := none }".into(),
        );
    }
    Ok(())
}
// 3. v3 `ExtSpec` + `DeployBudgetExtSpec` + `DomainHooks` Streaming Hash Verifier
struct Ch(Hasher);
impl Ch {
    fn new(dom: &str) -> Self {
        let mut hr = Hasher::new();
        hr.update_domain(dom);
        Self(hr)
    }
    fn t(&mut self, v: u8) {
        self.0.update(&[v]);
    }
    fn u(&mut self, v: u64) {
        self.0.update(&v.to_le_bytes());
    }
    fn i(&mut self, v: i64) {
        self.0.update(&v.to_le_bytes());
    }
    fn b(&mut self, v: bool) {
        self.t(u8::from(v));
    }
    fn s(&mut self, v: &str) {
        self.0.update_len_prefixed(v.as_bytes());
    }
    fn d(&mut self, v: Digest) {
        self.0.update(v.as_bytes());
    }
    fn b5(&mut self, b: Budget5) {
        for x in [b.ln, b.ld, b.lm, b.qm, b.cv] {
            self.u(x);
        }
    }
    fn ob5(&mut self, o: Option<Budget5>) {
        self.b(o.is_some());
        if let Some(b) = o {
            self.b5(b);
        }
    }
    fn ou(&mut self, o: Option<u64>) {
        self.b(o.is_some());
        if let Some(v) = o {
            self.u(v);
        }
    }
    fn fin(self) -> Digest {
        self.0.finalize()
    }
}
fn ups(l: &mut Vec<HEntry>, name: String, d: Digest, hk: u8) {
    if let Some(s) = l.iter_mut().find(|x| x.0 == name) {
        s.1 = d;
        s.2 = hk;
    } else {
        l.push((name, d, hk));
    }
}
fn pu_s(l: &mut Vec<String>, s: String) {
    if !l.contains(&s) {
        l.push(s);
    }
}
fn fmt_uv(n: &str, al: &Option<String>) -> String {
    match al {
        Some(a) => format!("{n} as {a}"),
        None => n.into(),
    }
}
fn is_rat(t: &CType) -> bool {
    matches!(t.strip(), CType::Rat | CType::Real(_))
}
fn elem_ty(t: &CType) -> Option<CType> {
    match t.strip() {
        CType::Array(e, ..) | CType::Set(e, _) | CType::Dist(e) => Some((**e).clone()),
        CType::Bytes(_) => Some(CType::U8),
        CType::Map(_, v, _) => Some((**v).clone()),
        _ => None,
    }
}
fn fmt_dim_s(d: &DimM, o: &mut String) {
    match d {
        DimM::Lit(v) => o.push_str(&v.to_string()),
        DimM::Param(s) => o.push_str(s),
    }
}
fn fmt_rng_s(a: &DimM, b: &DimM, o: &mut String) {
    o.push('[');
    fmt_dim_s(a, o);
    if !matches!((a,b),(DimM::Lit(x),DimM::Lit(y)) if x==y)
        && !matches!((a,b),(DimM::Param(x),DimM::Param(y)) if x==y)
    {
        o.push_str("..");
        fmt_dim_s(b, o);
    }
    o.push(']');
}
fn canon_ty_str(t: &CType, o: &mut String) {
    match t {
        CType::Graded {
            lin,
            sec,
            pub_exp,
            inner,
        } => {
            if *lin {
                o.push_str("linear ");
            }
            canon_ty_str(inner, o);
            if *sec {
                o.push_str(" secret");
            } else if *pub_exp {
                o.push_str(" public");
            }
        }
        CType::U64 => o.push_str("U64"),
        CType::Bool => o.push_str("Bool"),
        CType::Unit => o.push_str("Unit"),
        CType::U8 => o.push_str("U8"),
        CType::I64 => o.push_str("I64"),
        CType::Rat => o.push_str("Rat"),
        CType::Entropy => o.push_str("Entropy"),
        CType::Cert => o.push_str("Cert"),
        CType::Real(None) => o.push_str("Real"),
        CType::Real(Some((n, d))) => o.push_str(&format!("Real +- {}/{d}", *n as i64)),
        CType::Fixed(s) => o.push_str(&format!("Fixed<{s}>")),
        CType::Bytes(b) => {
            o.push_str("Bytes");
            if let Some((a, b)) = b {
                fmt_rng_s(a, b, o);
            }
        }
        CType::Array(e, a, b) => {
            o.push_str("Array<");
            canon_ty_str(e, o);
            o.push('>');
            fmt_rng_s(a, b, o);
        }
        CType::Bitset(w) => {
            o.push_str("Bitset<");
            fmt_dim_s(w, o);
            o.push('>');
        }
        CType::Map(k, v, c) => {
            o.push_str("Map<");
            canon_ty_str(k, o);
            o.push_str(", ");
            canon_ty_str(v, o);
            o.push('>');
            if let Some(d) = c {
                o.push('[');
                fmt_dim_s(d, o);
                o.push(']');
            }
        }
        CType::Set(e, c) => {
            o.push_str("Set<");
            canon_ty_str(e, o);
            o.push('>');
            if let Some(d) = c {
                o.push('[');
                fmt_dim_s(d, o);
                o.push(']');
            }
        }
        CType::Option(e) | CType::Dist(e) | CType::Chan(e) => {
            o.push_str(match t {
                CType::Option(_) => "Option<",
                CType::Dist(_) => "Dist<",
                _ => "Chan<",
            });
            canon_ty_str(e, o);
            o.push('>');
        }
        CType::Result(ok, er) => {
            o.push_str("Result<");
            canon_ty_str(ok, o);
            o.push_str(", ");
            if let Some(e) = er {
                canon_ty_str(e, o);
            } else {
                o.push_str("Reject");
            }
            o.push('>');
        }
        CType::Bag(s, c) => {
            o.push_str(&format!("Bag<{s}>"));
            if let Some(d) = c {
                o.push('[');
                fmt_dim_s(d, o);
                o.push(']');
            }
        }
        CType::Spec(l) => {
            o.push_str("Spec");
            if let Some(v) = l {
                o.push_str(&format!("<{v}>"));
            }
        }
        CType::Named(n) => o.push_str(n),
    }
}
fn h_v3_ty(t: &CType, pm: &HashMap<String, u64>, c: &mut Ch, d: usize) -> Result<(), String> {
    if d > MAX_D {
        return Err("ty depth".into());
    }
    match t {
        CType::U64 => c.t(0),
        CType::I64 => c.t(1),
        CType::U8 => c.t(2),
        CType::Bool => c.t(3),
        CType::Unit => c.t(4),
        CType::Rat => c.t(5),
        CType::Fixed(s) => {
            c.t(6);
            c.u(*s);
        }
        CType::Real(ep) => {
            c.t(7);
            let (n, dn) = ep.map_or((0i64, 1u64), |(n, dn)| (n as i64, dn));
            c.i(n);
            c.u(dn);
        }
        CType::Bytes(b) => {
            c.t(8);
            let (lo, hi) = match b {
                Some((a, b)) => (res_dim(a, pm)?, res_dim(b, pm)?),
                None => (0, MAX_ARR),
            };
            c.u(lo);
            c.u(hi);
        }
        CType::Array(e, a, b) => {
            c.t(9);
            h_v3_ty(e, pm, c, d + 1)?;
            c.u(res_dim(a, pm)?);
            c.u(res_dim(b, pm)?);
        }
        CType::Bitset(w) => {
            c.t(10);
            c.u(res_dim(w, pm)?);
        }
        CType::Map(k, v, _) => {
            c.t(11);
            h_v3_ty(k, pm, c, d + 1)?;
            h_v3_ty(v, pm, c, d + 1)?;
        }
        CType::Set(e, _) | CType::Option(e) | CType::Dist(e) | CType::Chan(e) => {
            c.t(match t {
                CType::Set(..) => 12,
                CType::Option(_) => 13,
                CType::Dist(_) => 17,
                _ => 20,
            });
            h_v3_ty(e, pm, c, d + 1)?;
        }
        CType::Result(ok, er) => {
            c.t(14);
            h_v3_ty(ok, pm, c, d + 1)?;
            if let Some(e) = er {
                h_v3_ty(e, pm, c, d + 1)?;
            } else {
                c.t(15);
                c.s("Reject");
            }
        }
        CType::Named(n) => {
            c.t(15);
            c.s(n);
        }
        CType::Cert => {
            c.t(15);
            c.s("Cert");
        }
        CType::Entropy => {
            c.t(16);
            c.u(DEF_ENT);
        }
        CType::Spec(l) => {
            c.t(18);
            c.u(l.unwrap_or(0));
        }
        CType::Bag(s, _) => {
            c.t(19);
            c.t(15);
            c.s(s);
        }
        CType::Graded {
            lin, sec, inner, ..
        } => {
            c.t(21);
            c.b(*lin);
            c.b(*sec);
            h_v3_ty(inner, pm, c, d + 1)?;
        }
    }
    Ok(())
}
struct V3E<'a> {
    pm: &'a HashMap<String, u64>,
    runs: &'a [&'a str],
    vt: HashMap<String, CType>,
    dr: &'a HashMap<String, CType>,
    dp: &'a HashMap<String, Vec<CType>>,
    sf: &'a HashMap<(String, String), CType>,
    af: HashMap<(String, String), CType>,
}
impl<'a> V3E<'a> {
    fn fty(&self, bt: &CType, f: &str) -> Option<CType> {
        match bt.strip() {
            CType::Named(s) => self.sf.get(&(s.clone(), f.into())).cloned(),
            _ => None,
        }
    }
    fn lv_ty(&self, lv: &CLVal) -> Option<CType> {
        match lv {
            CLVal::Var(v) => self.vt.get(v).cloned(),
            CLVal::Field(b, f) => self.fty(&self.lv_ty(b)?, f),
            CLVal::Index(b, _) => elem_ty(&self.lv_ty(b)?),
        }
    }
    fn infer(&self, e: &CExpr<String>, d: usize) -> Option<CType> {
        if d > 64 {
            return None;
        }
        match e {
            CExpr::Bool(_)
            | CExpr::Emp
            | CExpr::Un(b'!', _)
            | CExpr::Quant(..)
            | CExpr::QTyped(..)
            | CExpr::Bin(0..=9, ..) => Some(CType::Bool),
            CExpr::Unit => Some(CType::Unit),
            CExpr::Var(n) => self.vt.get(n).cloned(),
            CExpr::Un(b'-', x) => self.infer(x, d + 1),
            CExpr::Field(b, f) => {
                if let CExpr::Var(al) = &**b {
                    if let Some(t) = self.af.get(&(al.clone(), f.clone())) {
                        return Some(t.clone());
                    } else if self.runs.contains(&al.as_str()) {
                        return self.vt.get(f).cloned();
                    }
                }
                self.fty(&self.infer(b, d + 1)?, f)
            }
            CExpr::Index(b, _) => elem_ty(&self.infer(b, d + 1)?),
            CExpr::Range(n, ..) => (n == "count").then_some(CType::U64),
            CExpr::Bin(15..=18, l, r) => {
                let (lt, rt) = (self.infer(l, d + 1), self.infer(r, d + 1));
                if lt.as_ref().is_some_and(is_rat) || rt.as_ref().is_some_and(is_rat) {
                    Some(CType::Rat)
                } else {
                    lt.or(rt)
                }
            }
            CExpr::Bin(..) => Some(CType::U64),
            CExpr::Ite(_, t, el) => {
                let (tt, et) = (self.infer(t, d + 1), self.infer(el, d + 1));
                if tt.as_ref().is_some_and(is_rat) || et.as_ref().is_some_and(is_rat) {
                    Some(CType::Rat)
                } else {
                    tt.or(et)
                }
            }
            CExpr::Let(v, val, bd) => {
                let mut c2 = Self {
                    pm: self.pm,
                    runs: self.runs,
                    vt: self.vt.clone(),
                    dr: self.dr,
                    dp: self.dp,
                    sf: self.sf,
                    af: self.af.clone(),
                };
                if let Some(vt) = self.infer(val, d + 1) {
                    c2.vt.insert(v.clone(), vt);
                }
                c2.infer(bd, d + 1)
            }
            CExpr::Struct(n, _) | CExpr::EnumV(n, _, _) => Some(CType::Named(n.clone())),
            CExpr::Chan(_, Some(t)) => Some(CType::Chan(Box::new(t.clone()))),
            CExpr::Call(n, a) => match n.as_str() {
                "old" => a.first().and_then(|x| self.infer(x, d + 1)),
                "to_real" | "prob" | "expected" => Some(CType::Rat),
                "to_i64" => Some(CType::I64),
                "len" | "popcount" | "log2" => Some(CType::U64),
                "bit" | "happens_before" | "always" | "eventually" | "until" | "fair" | "knows"
                | "common_knowledge" | "owns" | "disjoint" => Some(CType::Bool),
                "abs" | "min" | "max" | "clamp" => {
                    if a.iter()
                        .any(|x| self.infer(x, d + 1).as_ref().is_some_and(is_rat))
                    {
                        Some(CType::Rat)
                    } else {
                        a.first().and_then(|x| self.infer(x, d + 1))
                    }
                }
                other => self.dr.get(other).cloned(),
            },
            _ => None,
        }
    }
}
fn try_rat(l: &CExpr<String>, r: &CExpr<String>) -> Option<(i64, u64)> {
    let CExpr::Int(dn) = *r else {
        return None;
    };
    if dn == 0 {
        return None;
    }
    let sn = match l {
        CExpr::Int(n) => i64::try_from(*n).ok()?,
        CExpr::Un(b'-', x) => {
            if let CExpr::Int(n) = **x {
                if n == (i64::MAX as u64) + 1 {
                    i64::MIN
                } else {
                    -i64::try_from(n).ok()?
                }
            } else {
                return None;
            }
        }
        _ => return None,
    };
    let (rn, rd) = norm_rat(sn, dn);
    Some((rn as i64, rd))
}
fn h_v3_expr(
    e: &CExpr<String>,
    exp: Option<&CType>,
    ctx: &mut V3E<'_>,
    c: &mut Ch,
    hk: &mut u8,
    d: usize,
) -> Result<(), String> {
    if d > MAX_D {
        return Err("expr depth".into());
    }
    let rc = exp.is_some_and(is_rat);
    match e {
        CExpr::Int(v) => {
            if exp.is_some_and(|t| matches!(t.strip(), CType::I64))
                && let Ok(s) = i64::try_from(*v)
            {
                c.t(1);
                c.i(s);
            } else {
                c.t(0);
                c.u(*v);
            }
        }
        CExpr::Bool(b) => {
            c.t(3);
            c.b(*b);
        }
        CExpr::Unit => c.t(4),
        CExpr::Emp => {
            c.t(18);
            c.s("emp");
            c.u(0);
        }
        CExpr::Var(n) => {
            c.t(6);
            c.s(n);
        }
        CExpr::Field(b, f) => {
            if let CExpr::Var(al) = &**b
                && ctx.runs.contains(&al.as_str())
            {
                c.t(26);
                c.s(al);
                c.s(f);
            } else {
                c.t(13);
                h_v3_expr(b, None, ctx, c, hk, d + 1)?;
                c.s(f);
            }
        }
        CExpr::Index(b, ix) => {
            c.t(12);
            h_v3_expr(b, None, ctx, c, hk, d + 1)?;
            h_v3_expr(ix, None, ctx, c, hk, d + 1)?;
        }
        CExpr::Un(b'!' | b'~', x) => {
            c.t(8);
            c.t(if matches!(e, CExpr::Un(b'!', _)) {
                0
            } else {
                2
            });
            h_v3_expr(x, None, ctx, c, hk, d + 1)?;
        }
        CExpr::Un(b'-', x) => {
            if rc
                && let CExpr::Bin(18, l, r) = &**x
                && let Some((n, dn)) = try_rat(l, r)
                && let Some(nn) = n.checked_neg()
            {
                c.t(2);
                c.i(nn);
                c.u(dn);
                return Ok(());
            }
            if let CExpr::Int(v) = **x {
                if v <= i64::MAX as u64 {
                    c.t(1);
                    c.i(-(v as i64));
                    return Ok(());
                } else if v == (i64::MAX as u64) + 1 {
                    c.t(1);
                    c.i(i64::MIN);
                    return Ok(());
                }
            }
            c.t(8);
            c.t(1);
            h_v3_expr(x, rc.then_some(&CType::Rat), ctx, c, hk, d + 1)?;
        }
        CExpr::Bin(op, l, r) => {
            if rc
                && *op == 18
                && let Some((n, dn)) = try_rat(l, r)
            {
                c.t(2);
                c.i(n);
                c.u(dn);
                return Ok(());
            }
            let oe = match op {
                4..=9 => (ctx.infer(l, 0).as_ref().is_some_and(is_rat)
                    || ctx.infer(r, 0).as_ref().is_some_and(is_rat))
                .then_some(&CType::Rat),
                15..=18 => (rc
                    || ctx.infer(l, 0).as_ref().is_some_and(is_rat)
                    || ctx.infer(r, 0).as_ref().is_some_and(is_rat))
                .then_some(&CType::Rat),
                _ => None,
            };
            let bo = match op {
                15 => 0,
                16 => 1,
                17 => 2,
                18 => 3,
                19 => 4,
                12 => 5,
                10 => 6,
                11 => 7,
                13 => 8,
                14 => 9,
                4 => 10,
                5 => 11,
                6 => 12,
                7 => 13,
                8 => 14,
                9 => 15,
                3 => 16,
                2 => 17,
                1 => 18,
                0 => 19,
                _ => return Err("binop".into()),
            };
            c.t(9);
            c.t(bo);
            h_v3_expr(l, oe, ctx, c, hk, d + 1)?;
            h_v3_expr(r, oe, ctx, c, hk, d + 1)?;
        }
        CExpr::Ite(cd, t, el) => {
            c.t(10);
            h_v3_expr(cd, None, ctx, c, hk, d + 1)?;
            let be = exp.cloned().or_else(|| {
                (ctx.infer(t, 0).as_ref().is_some_and(is_rat)
                    || ctx.infer(el, 0).as_ref().is_some_and(is_rat))
                .then_some(CType::Rat)
            });
            h_v3_expr(t, be.as_ref(), ctx, c, hk, d + 1)?;
            h_v3_expr(el, be.as_ref(), ctx, c, hk, d + 1)?;
        }
        CExpr::Let(v, val, bd) => {
            c.t(11);
            c.s(v);
            let vt = ctx.infer(val, 0);
            h_v3_expr(val, vt.as_ref(), ctx, c, hk, d + 1)?;
            let prev = match vt {
                Some(t) => ctx.vt.insert(v.clone(), t),
                None => ctx.vt.remove(v),
            };
            let r = h_v3_expr(bd, exp, ctx, c, hk, d + 1);
            if let Some(p) = prev {
                ctx.vt.insert(v.clone(), p);
            } else {
                ctx.vt.remove(v);
            }
            r?;
        }
        CExpr::Arr(es) => {
            c.t(16);
            let ee = exp.and_then(elem_ty);
            c.u(es.len() as u64);
            for x in es {
                h_v3_expr(x, ee.as_ref(), ctx, c, hk, d + 1)?;
            }
        }
        CExpr::Struct(n, fs) => {
            c.t(15);
            c.s(n);
            c.u(fs.len() as u64);
            for (k, v) in fs {
                c.s(k);
                let fe = ctx.sf.get(&(n.clone(), k.clone())).cloned();
                h_v3_expr(v, fe.as_ref(), ctx, c, hk, d + 1)?;
            }
        }
        CExpr::EnumV(en, va, a) => {
            c.t(17);
            c.s(en);
            c.s(va);
            c.u(a.len() as u64);
            for (i, x) in a.iter().enumerate() {
                let ae = (i == 0)
                    .then(|| match (exp.map(CType::strip), va.as_str()) {
                        (Some(CType::Option(t)), "Some") => Some((**t).clone()),
                        (Some(CType::Result(ok, _)), "Ok") => Some((**ok).clone()),
                        (Some(CType::Result(_, Some(er))), "Err") => Some((**er).clone()),
                        _ => None,
                    })
                    .flatten();
                h_v3_expr(x, ae.as_ref(), ctx, c, hk, d + 1)?;
            }
        }
        CExpr::Call(n, a) => match (n.as_str(), a.as_slice()) {
            ("len", [x]) => {
                c.t(14);
                h_v3_expr(x, None, ctx, c, hk, d + 1)?;
            }
            ("old", [x]) => {
                let sm = matches!(x, CExpr::Var(_))
                    || matches!(x, CExpr::Field(b, _) if matches!(**b, CExpr::Var(_)))
                    || matches!(x, CExpr::Index(b, _) if matches!(**b, CExpr::Var(_)) || matches!(&**b, CExpr::Field(b2, _) if matches!(**b2, CExpr::Var(_))));
                c.t(7);
                h_v3_expr(x, (!sm).then_some(exp).flatten(), ctx, c, hk, d + 1)?;
            }
            ("knows", [CExpr::Var(pr), x]) => {
                c.t(18);
                c.s("knows");
                c.u(2);
                c.t(5);
                c.s(pr);
                h_v3_expr(x, None, ctx, c, hk, d + 1)?;
            }
            ("region", [b, l]) => {
                c.t(18);
                c.s("mem_range");
                c.u(2);
                h_v3_expr(b, None, ctx, c, hk, d + 1)?;
                h_v3_expr(l, None, ctx, c, hk, d + 1)?;
            }
            _ => {
                if PHYS_BUILTINS.contains(&n.as_str()) {
                    *hk |= 1;
                } else if n == "crn_step" {
                    *hk |= 2;
                }
                let poly = matches!(n.as_str(), "abs" | "min" | "max" | "clamp")
                    && (rc
                        || a.iter()
                            .any(|x| ctx.infer(x, 0).as_ref().is_some_and(is_rat)));
                let pt = ctx.dp.get(n).cloned();
                c.t(18);
                c.s(n);
                c.u(a.len() as u64);
                for (i, x) in a.iter().enumerate() {
                    h_v3_expr(
                        x,
                        if poly {
                            Some(&CType::Rat)
                        } else {
                            pt.as_ref().and_then(|v| v.get(i))
                        },
                        ctx,
                        c,
                        hk,
                        d + 1,
                    )?;
                }
            }
        },
        CExpr::Range(n, v, lo, hi, bd) => {
            c.t(if n == "sum" { 21 } else { 22 });
            c.s(v);
            h_v3_expr(lo, None, ctx, c, hk, d + 1)?;
            h_v3_expr(hi, None, ctx, c, hk, d + 1)?;
            let p = ctx.vt.insert(v.clone(), CType::U64);
            let r = h_v3_expr(bd, (n == "sum").then_some(exp).flatten(), ctx, c, hk, d + 1);
            if let Some(t) = p {
                ctx.vt.insert(v.clone(), t);
            } else {
                ctx.vt.remove(v);
            }
            r?;
        }
        CExpr::Quant(fa, v, lo, hi, bd) => {
            c.t(if *fa { 19 } else { 20 });
            c.s(v);
            h_v3_expr(lo, None, ctx, c, hk, d + 1)?;
            h_v3_expr(hi, None, ctx, c, hk, d + 1)?;
            let p = ctx.vt.insert(v.clone(), CType::U64);
            let r = h_v3_expr(bd, None, ctx, c, hk, d + 1);
            if let Some(t) = p {
                ctx.vt.insert(v.clone(), t);
            } else {
                ctx.vt.remove(v);
            }
            r?;
        }
        CExpr::QTyped(fa, bs, bd) => {
            let mut sv = Vec::with_capacity(bs.len());
            for (v, _, ty) in bs {
                let t = ty.as_ref().ok_or("qtype")?;
                c.t(if *fa { 23 } else { 24 });
                c.s(v);
                h_v3_ty(t, ctx.pm, c, 0)?;
                sv.push((v.clone(), ctx.vt.insert(v.clone(), t.clone())));
            }
            let r = h_v3_expr(bd, None, ctx, c, hk, d + 1);
            for (v, p) in sv.into_iter().rev() {
                if let Some(t) = p {
                    ctx.vt.insert(v, t);
                } else {
                    ctx.vt.remove(&v);
                }
            }
            r?;
        }
        CExpr::Chan(_, Some(t)) => {
            let mut s = String::new();
            canon_ty_str(t, &mut s);
            c.t(18);
            c.s("new_chan");
            c.u(1);
            c.t(5);
            c.s(&s);
        }
        CExpr::Dist(t, os) => {
            c.t(18);
            c.s("dist_over");
            c.u((1 + os.len()) as u64);
            h_v3_expr(t, None, ctx, c, hk, d + 1)?;
            for x in os {
                h_v3_expr(x, None, ctx, c, hk, d + 1)?;
            }
        }
        CExpr::Do(rn, v, val) => {
            c.t(25);
            c.s(v);
            let vt = ctx.vt.get(v).cloned();
            h_v3_expr(val, vt.as_ref(), ctx, c, hk, d + 1)?;
            if let Some(r) = rn {
                c.t(6);
                c.s(r);
            } else {
                c.t(4);
            }
        }
        _ => return Err("bad v3 expr".into()),
    }
    Ok(())
}
fn h_v3_lv(lv: &CLVal, ctx: &mut V3E<'_>, c: &mut Ch, hk: &mut u8) -> Result<(), String> {
    match lv {
        CLVal::Var(v) => {
            c.t(0);
            c.s(v);
        }
        CLVal::Index(b, i) => {
            c.t(1);
            h_v3_lv(b, ctx, c, hk)?;
            h_v3_expr(i, None, ctx, c, hk, 0)?;
        }
        CLVal::Field(b, f) => {
            c.t(2);
            h_v3_lv(b, ctx, c, hk)?;
            c.s(f);
        }
    }
    Ok(())
}
fn res_eff(et: &mut HashMap<String, u64>, n: &str) -> u64 {
    if let Some(&t) = et.get(n) {
        t
    } else {
        let t = et.len() as u64;
        et.insert(n.into(), t);
        t
    }
}
#[allow(clippy::too_many_arguments)]
fn h_v3_stmt(
    st: &CStmt,
    ctx: &mut V3E<'_>,
    et: &mut HashMap<String, u64>,
    ept: &HashMap<String, Vec<CType>>,
    ok: Option<&CType>,
    c: &mut Ch,
    hk: &mut u8,
    d: usize,
) -> Result<(), String> {
    if d > MAX_D {
        return Err("stmt depth".into());
    }
    match st {
        CStmt::Req(e) | CStmt::Ens(e) => {
            c.t(u8::from(matches!(st, CStmt::Ens(_))));
            h_v3_expr(e, None, ctx, c, hk, 0)?;
        }
        CStmt::Let(n, v) => {
            c.t(2);
            c.s(n);
            let vt = ctx.infer(v, 0);
            h_v3_expr(v, vt.as_ref(), ctx, c, hk, 0)?;
            if let Some(t) = vt {
                ctx.vt.insert(n.clone(), t);
            }
        }
        CStmt::Pick(v, lo, hi, pr, tie) => {
            c.t(3);
            c.s(v);
            h_v3_expr(lo, None, ctx, c, hk, 0)?;
            h_v3_expr(hi, None, ctx, c, hk, 0)?;
            let prev = ctx.vt.insert(v.clone(), CType::U64);
            let r = h_v3_expr(pr, None, ctx, c, hk, 0);
            if let Some(p) = prev {
                ctx.vt.insert(v.clone(), p);
            } else {
                ctx.vt.remove(v);
            }
            r?;
            ctx.vt.insert(v.clone(), CType::U64);
            c.u(match tie.as_str() {
                "smallest" => 1,
                "largest" => 2,
                _ => 0,
            });
        }
        CStmt::Next(lv, v) => {
            c.t(4);
            let lt = ctx.lv_ty(lv);
            h_v3_lv(lv, ctx, c, hk)?;
            h_v3_expr(v, lt.as_ref(), ctx, c, hk, 0)?;
        }
        CStmt::Emit(pt, args) => {
            let tg = res_eff(et, pt);
            c.t(5);
            c.s(pt);
            c.u(tg);
            c.u(args.len() as u64);
            let pts = ept.get(pt);
            for (i, a) in args.iter().enumerate() {
                h_v3_expr(a, pts.and_then(|v| v.get(i)), ctx, c, hk, 0)?;
            }
        }
        CStmt::Declass(e, to, wh) => {
            c.t(6);
            h_v3_expr(e, None, ctx, c, hk, 0)?;
            c.b(wh.is_some());
            if let Some(w) = wh {
                h_v3_expr(w, None, ctx, c, hk, 0)?;
            }
            c.b(to.is_some());
            if let Some(t) = to {
                c.s(t);
            }
        }
        CStmt::Persist => c.t(7),
        CStmt::ReplyOk(e) | CStmt::ChunkReply(e) => {
            c.t(9);
            h_v3_expr(e, ok, ctx, c, hk, 0)?;
        }
        CStmt::ReplyReject => c.t(10),
        CStmt::If(cd, th, el) => {
            c.t(8);
            h_v3_expr(cd, None, ctx, c, hk, 0)?;
            let sv = ctx.vt.clone();
            c.u(th.len() as u64);
            for x in th {
                h_v3_stmt(x, ctx, et, ept, ok, c, hk, d + 1)?;
            }
            ctx.vt = sv.clone();
            let es = el.as_deref().unwrap_or(&[]);
            c.u(es.len() as u64);
            for x in es {
                h_v3_stmt(x, ctx, et, ept, ok, c, hk, d + 1)?;
            }
            ctx.vt = sv;
        }
    }
    Ok(())
}
fn h_or_tree(
    rs: &[(String, CExpr<String>)],
    ctx: &mut V3E<'_>,
    c: &mut Ch,
    hk: &mut u8,
) -> Result<(), String> {
    if rs.len() == 1 {
        return h_v3_expr(&rs[0].1, None, ctx, c, hk, 0);
    }
    let m = rs.len() / 2;
    c.t(9);
    c.t(17);
    h_or_tree(&rs[..m], ctx, c, hk)?;
    h_or_tree(&rs[m..], ctx, c, hk)
}
fn h_param_raw(
    name: &str,
    ty_f: impl FnOnce(&mut Ch) -> Result<(), String>,
    val_f: impl FnOnce(&mut Ch) -> Result<(), String>,
) -> Result<Digest, String> {
    let mut c = Ch::new("pa");
    c.s(name);
    ty_f(&mut c)?;
    val_f(&mut c)?;
    Ok(c.fin())
}
fn h_struct_item(st: &StructM, pm: &HashMap<String, u64>) -> Result<Digest, String> {
    let mut c = Ch::new("st");
    c.s(&st.name);
    c.b(st.linear);
    c.u(st.fields.len() as u64);
    for (n, t) in &st.fields {
        c.s(n);
        h_v3_ty(t, pm, &mut c, 0)?;
    }
    Ok(c.fin())
}
fn h_enum_item(en: &EnumM, pm: &HashMap<String, u64>) -> Result<Digest, String> {
    let mut c = Ch::new("en");
    c.s(&en.name);
    c.u(en.variants.len() as u64);
    for (v, pts) in &en.variants {
        c.s(v);
        c.u(pts.len() as u64);
        for t in pts {
            h_v3_ty(t, pm, &mut c, 0)?;
        }
    }
    Ok(c.fin())
}
fn h_eff_item(
    name: &str,
    tag: u64,
    ps: &[(String, CType)],
    pm: &HashMap<String, u64>,
) -> Result<Digest, String> {
    let mut c = Ch::new("ef");
    c.s(name);
    c.u(tag);
    c.u(ps.len() as u64);
    for (n, t) in ps {
        c.s(n);
        h_v3_ty(t, pm, &mut c, 0)?;
    }
    Ok(c.fin())
}
fn h_entropies(
    es: &[(String, Option<DimM>)],
    pm: &HashMap<String, u64>,
    c: &mut Ch,
) -> Result<(), String> {
    c.u(es.len() as u64);
    for (n, d) in es {
        c.s(n);
        c.u(match d {
            Some(x) => {
                let v = res_dim(x, pm)?;
                if v == 0 { DEF_ENT } else { v }
            }
            None => DEF_ENT,
        });
    }
    Ok(())
}
fn h_dig_list(c: &mut Ch, hk: &mut u8, l: &[HEntry]) {
    c.u(l.len() as u64);
    for (_, d, h0) in l {
        c.d(*d);
        *hk |= *h0;
    }
}
#[allow(clippy::too_many_arguments)]
fn h_hdr(
    c: &mut Ch,
    hk: &mut u8,
    name: &str,
    ps: &[HEntry],
    ss: &[HEntry],
    es: &[HEntry],
    ds: &[HEntry],
    vs: &[String],
) {
    c.s(name);
    for l in [ps, ss, es, ds] {
        h_dig_list(c, hk, l);
    }
    c.u(vs.len() as u64);
    for v in vs {
        c.s(v);
        if PHYS_VOCABS.contains(&v.as_str()) {
            *hk |= 1;
        }
    }
}
fn append_effs(
    efs: &mut Vec<HEntry>,
    et: &mut HashMap<String, u64>,
    ape: &[&EffM],
    pv: &HashMap<String, u64>,
) -> Result<(), String> {
    let mut ex: HashSet<String> = efs.iter().map(|x| x.0.clone()).collect();
    let pm: HashMap<&str, &EffM> = ape.iter().map(|e| (e.name.as_str(), *e)).collect();
    let mut ms: Vec<(u64, String)> = et
        .iter()
        .filter(|(n, _)| !ex.contains(*n))
        .map(|(n, &t)| (t, n.clone()))
        .collect();
    ms.sort_by_key(|x| x.0);
    for (t, n) in ms {
        let ps = pm.get(n.as_str()).map_or(&[][..], |d| d.params.as_slice());
        ex.insert(n.clone());
        efs.push((n.clone(), h_eff_item(&n, t, ps, pv)?, 0));
    }
    for d in ape {
        if ex.insert(d.name.clone()) {
            let t = res_eff(et, &d.name);
            efs.push((d.name.clone(), h_eff_item(&d.name, t, &d.params, pv)?, 0));
        }
    }
    Ok(())
}
struct V3Top<'a> {
    pv: HashMap<String, u64>,
    ph: HashMap<Digest, u64>,
    ps: Vec<HEntry>,
    ss: Vec<HEntry>,
    es: Vec<HEntry>,
    ds: Vec<HEntry>,
    vs: Vec<String>,
    eps: Vec<HEntry>,
    peffs: Vec<&'a EffM>,
    vinvs: Vec<(Digest, u8)>,
    vt: HashMap<String, CType>,
    dr: HashMap<String, CType>,
    dp: HashMap<String, Vec<CType>>,
    sf: HashMap<(String, String), CType>,
    hps: HashMap<&'a str, Vec<&'a HyperM>>,
    machs: HashMap<&'a str, &'a BlockM>,
}
impl<'a> V3Top<'a> {
    fn ctx<'b>(&'b self, pm: &'b HashMap<String, u64>, vt: HashMap<String, CType>) -> V3E<'b> {
        V3E {
            pm,
            runs: &[],
            vt,
            dr: &self.dr,
            dp: &self.dp,
            sf: &self.sf,
            af: HashMap::new(),
        }
    }
    fn h_hyper_into(
        &self,
        hb: &HyperM,
        pm: &HashMap<String, u64>,
        vt: &HashMap<String, CType>,
        c: &mut Ch,
        hk: &mut u8,
    ) -> Result<(String, String), String> {
        match hb {
            HyperM::Forall(a, b, e) => {
                let rs = [a.as_str(), b.as_str()];
                let mut ctx = V3E {
                    pm,
                    runs: &rs,
                    vt: vt.clone(),
                    dr: &self.dr,
                    dp: &self.dp,
                    sf: &self.sf,
                    af: HashMap::new(),
                };
                h_v3_expr(e, None, &mut ctx, c, hk, 0)?;
                Ok((a.clone(), b.clone()))
            }
            HyperM::ConstTime => {
                let eqf = |c: &mut Ch, f: &str| {
                    c.t(9);
                    c.t(10);
                    c.t(26);
                    c.s("run1");
                    c.s(f);
                    c.t(26);
                    c.s("run2");
                    c.s(f);
                };
                c.t(9);
                c.t(18);
                c.t(9);
                c.t(16);
                eqf(c, "public_inputs");
                eqf(c, "declassified");
                c.t(9);
                c.t(16);
                eqf(c, "public_outputs");
                c.t(9);
                c.t(16);
                eqf(c, "branch_trace");
                c.t(9);
                c.t(16);
                eqf(c, "mem_trace");
                eqf(c, "cost");
                Ok(("run1".into(), "run2".into()))
            }
            HyperM::DiffPriv(n, d) => {
                c.t(18);
                c.s("diff_private");
                c.u(3);
                c.t(6);
                c.s("run1");
                c.t(6);
                c.s("run2");
                c.t(2);
                c.i(*n as i64);
                c.u(*d);
                Ok(("run1".into(), "run2".into()))
            }
        }
    }
    fn h_param(
        &self,
        p: &ParamM,
        pm: &HashMap<String, u64>,
        vt: &HashMap<String, CType>,
    ) -> Result<(Digest, u8), String> {
        let (mut c, mut hk) = (Ch::new("pa"), 0u8);
        c.s(&p.name);
        h_v3_ty(&p.ty, pm, &mut c, 0)?;
        h_v3_expr(
            &p.val,
            Some(&p.ty),
            &mut self.ctx(pm, vt.clone()),
            &mut c,
            &mut hk,
            0,
        )?;
        Ok((c.fin(), hk))
    }
    fn h_def(&self, df: &DefM) -> Result<(Digest, u8), String> {
        let (mut c, mut hk, mut lvt) = (Ch::new("df"), 0u8, self.vt.clone());
        c.s(&df.name);
        c.u(df.params.len() as u64);
        for (n, t) in &df.params {
            c.s(n);
            h_v3_ty(t, &self.pv, &mut c, 0)?;
            lvt.insert(n.clone(), t.clone());
        }
        h_v3_ty(&df.ret, &self.pv, &mut c, 0)?;
        h_v3_expr(
            &df.body,
            Some(&df.ret),
            &mut self.ctx(&self.pv, lvt),
            &mut c,
            &mut hk,
            0,
        )?;
        Ok((c.fin(), hk))
    }
    fn h_ind(&self, ind: &IndM) -> Result<(Digest, u8), String> {
        if ind.rules.is_empty() {
            return Err("empty ind".into());
        }
        let (mut c, mut hk, mut lvt) = (Ch::new("df"), 0u8, self.vt.clone());
        c.s(&ind.name);
        c.u(ind.params.len() as u64);
        for (n, t) in &ind.params {
            c.s(n);
            h_v3_ty(t, &self.pv, &mut c, 0)?;
            lvt.insert(n.clone(), t.clone());
        }
        c.t(3);
        h_or_tree(&ind.rules, &mut self.ctx(&self.pv, lvt), &mut c, &mut hk)?;
        Ok((c.fin(), hk))
    }
    fn h_ext(
        &self,
        ep: &ExtM,
        pm: &HashMap<String, u64>,
        vt: &HashMap<String, CType>,
    ) -> Result<(Digest, u8), String> {
        let (mut c, mut hk) = (Ch::new("ep"), 0u8);
        c.s(&ep.name);
        c.u(ep.effects.len() as u64);
        for e in &ep.effects {
            c.s(&e.name);
        }
        c.u(ep.events.len() as u64);
        for e in &ep.events {
            c.s(e);
        }
        let mut ctx = self.ctx(pm, vt.clone());
        c.u(ep.assumes.len() as u64);
        for a in &ep.assumes {
            h_v3_expr(a, None, &mut ctx, &mut c, &mut hk, 0)?;
        }
        Ok((c.fin(), hk))
    }
    fn h_ass(
        &self,
        name: &str,
        ass: &[CExpr<String>],
        pm: &HashMap<String, u64>,
        vt: &HashMap<String, CType>,
    ) -> Result<(Digest, u8), String> {
        let (mut c, mut hk) = (Ch::new("ep"), 0u8);
        c.s(name);
        c.u(0);
        c.u(0);
        c.u(ass.len() as u64);
        let mut ctx = self.ctx(pm, vt.clone());
        for a in ass {
            h_v3_expr(a, None, &mut ctx, &mut c, &mut hk, 0)?;
        }
        Ok((c.fin(), hk))
    }
    fn h_states(
        &self,
        sts: &[StateM],
        pm: &HashMap<String, u64>,
        vt: &mut HashMap<String, CType>,
        hk: &mut u8,
    ) -> Result<Digest, String> {
        let mut c = Ch::new("st_blk");
        c.u(sts.len() as u64);
        for st in sts {
            vt.insert(st.name.clone(), st.ty.clone());
            c.s(&st.name);
            c.b(st.durable);
            h_v3_ty(&st.ty, pm, &mut c, 0)?;
            c.b(st.init.is_some());
            if let Some(ref ie) = st.init {
                h_v3_expr(
                    ie,
                    Some(&st.ty),
                    &mut self.ctx(pm, vt.clone()),
                    &mut c,
                    hk,
                    0,
                )?;
            }
        }
        Ok(c.fin())
    }
    #[allow(clippy::too_many_arguments)]
    fn h_handler(
        &self,
        hm: &HandM,
        ci: u64,
        pv: &HashMap<String, u64>,
        bvt: &HashMap<String, CType>,
        et: &mut HashMap<String, u64>,
        ept: &HashMap<String, Vec<CType>>,
        c: &mut Ch,
        hk: &mut u8,
    ) -> Result<(), String> {
        let mut vt = bvt.clone();
        c.s(&hm.name);
        c.u(ci);
        c.u(hm.params.len() as u64);
        for (n, t) in &hm.params {
            c.s(n);
            h_v3_ty(t, pv, c, 0)?;
            vt.insert(n.clone(), t.clone());
        }
        h_v3_ty(&hm.ok_ty, pv, c, 0)?;
        c.u((hm.whens.len() + hm.stmts.len()) as u64);
        let mut ctx = self.ctx(pv, vt);
        for w in &hm.whens {
            c.t(0);
            h_v3_expr(w, None, &mut ctx, c, hk, 0)?;
        }
        for st in &hm.stmts {
            h_v3_stmt(st, &mut ctx, et, ept, Some(&hm.ok_ty), c, hk, 0)?;
        }
        Ok(())
    }
    fn h_invs(
        &self,
        invs: &[CExpr<String>],
        ctx: &mut V3E<'_>,
        c: &mut Ch,
        hk: &mut u8,
    ) -> Result<(), String> {
        c.u((self.vinvs.len() + invs.len()) as u64);
        for &(d, h0) in &self.vinvs {
            c.d(d);
            *hk |= h0;
        }
        for x in invs {
            let mut ic = Ch::new("ex");
            h_v3_expr(x, None, ctx, &mut ic, hk, 0)?;
            c.d(ic.fin());
        }
        Ok(())
    }
    fn h_hypers(
        &self,
        inl: &[HyperM],
        tgt: &str,
        pv: &HashMap<String, u64>,
        vt: &HashMap<String, CType>,
        sc: &mut Ch,
        hk: &mut u8,
    ) -> Result<(), String> {
        let hs: Vec<_> = inl
            .iter()
            .chain(
                self.hps
                    .get(tgt)
                    .into_iter()
                    .flat_map(|v| v.iter().copied()),
            )
            .collect();
        sc.u(hs.len() as u64);
        for hb in hs {
            let (mut c, mut h0) = (Ch::new("hb"), 0u8);
            let (r1, r2) = self.h_hyper_into(hb, pv, vt, &mut c, &mut h0)?;
            sc.s(&r1);
            sc.s(&r2);
            sc.d(c.fin());
            *hk |= h0;
        }
        Ok(())
    }
    fn push_hyper_defs(
        &self,
        pfx: &str,
        inl: &[HyperM],
        tgt: &str,
        pv: &HashMap<String, u64>,
        vt: &HashMap<String, CType>,
        ds: &mut Vec<HEntry>,
    ) -> Result<(), String> {
        for (i, hb) in inl
            .iter()
            .chain(
                self.hps
                    .get(tgt)
                    .into_iter()
                    .flat_map(|v| v.iter().copied()),
            )
            .enumerate()
        {
            let (mut c, mut h0) = (Ch::new("df"), 0u8);
            let (r1, r2) = match hb {
                HyperM::Forall(a, b, _) => (a.as_str(), b.as_str()),
                _ => ("run1", "run2"),
            };
            let nm = format!("{pfx}_{i}_{r1}_{r2}");
            c.s(&nm);
            c.u(0);
            c.t(3);
            self.h_hyper_into(hb, pv, vt, &mut c, &mut h0)?;
            ds.push((nm, c.fin(), h0));
        }
        Ok(())
    }
    fn collect_vb(&mut self, vb: &'a VocabM) -> Result<(), String> {
        pu_s(&mut self.vs, vb.name.clone());
        let mut vass = Vec::new();
        for vi in &vb.items {
            match vi {
                VItem::Use(n, al) => pu_s(&mut self.vs, fmt_uv(n, al)),
                VItem::Param(p) => {
                    let (d, hk) = self.h_param(p, &self.pv, &self.vt)?;
                    if matches!(p.ty, CType::U64)
                        && let Some(v) = eval_u64(&p.val, &self.ph)
                    {
                        self.pv.insert(p.name.clone(), v);
                        self.ph.insert(h(&p.name), v);
                    }
                    ups(&mut self.ps, p.name.clone(), d, hk);
                }
                VItem::Struct(s) => {
                    ups(&mut self.ss, s.name.clone(), h_struct_item(s, &self.pv)?, 0)
                }
                VItem::Enum(e) => ups(&mut self.es, e.name.clone(), h_enum_item(e, &self.pv)?, 0),
                VItem::Def(df) => {
                    let (d, hk) = self.h_def(df)?;
                    ups(&mut self.ds, df.name.clone(), d, hk);
                }
                VItem::Ind(ind) => {
                    let (d, hk) = self.h_ind(ind)?;
                    ups(&mut self.ds, ind.name.clone(), d, hk);
                }
                VItem::Ext(ep) => {
                    for ef in &ep.effects {
                        if !self.peffs.iter().any(|x| x.name == ef.name) {
                            self.peffs.push(ef);
                        }
                    }
                    let (d, hk) = self.h_ext(ep, &self.pv, &self.vt)?;
                    ups(&mut self.eps, ep.name.clone(), d, hk);
                }
                VItem::Assume(a) => vass.push(a.clone()),
                VItem::Inv(iv) => {
                    let (mut c, mut hk) = (Ch::new("ex"), 0u8);
                    h_v3_expr(
                        iv,
                        None,
                        &mut self.ctx(&self.pv, self.vt.clone()),
                        &mut c,
                        &mut hk,
                        0,
                    )?;
                    self.vinvs.push((c.fin(), hk));
                }
            }
        }
        if !vass.is_empty() {
            let nm = format!("{}_assumptions", vb.name);
            let (d, hk) = self.h_ass(&nm, &vass, &self.pv, &self.vt)?;
            ups(&mut self.eps, nm, d, hk);
        }
        Ok(())
    }
    fn ext_params(&self, loc: &[ParamM]) -> Result<ExtPRes, String> {
        let (mut ps, mut pv, mut ph, mut vt) = (
            self.ps.clone(),
            self.pv.clone(),
            self.ph.clone(),
            self.vt.clone(),
        );
        for p in loc {
            let (d, hk) = self.h_param(p, &pv, &vt)?;
            if matches!(p.ty, CType::U64)
                && let Some(v) = eval_u64(&p.val, &ph)
            {
                pv.insert(p.name.clone(), v);
                ph.insert(h(&p.name), v);
            }
            vt.insert(p.name.clone(), p.ty.clone());
            ups(&mut ps, p.name.clone(), d, hk);
        }
        Ok((ps, pv, ph, vt))
    }
    fn merge_vs(&self, loc: &[(String, Option<String>)]) -> Vec<String> {
        let mut v = self.vs.clone();
        for (n, al) in loc {
            pu_s(&mut v, fmt_uv(n, al));
        }
        v
    }
    fn h_mach(
        &self,
        m: &'a BlockM,
        extra_ps: &[HEntry],
        c: &mut Ch,
        hk: &mut u8,
    ) -> Result<HashMap<Digest, u64>, String> {
        let (mut ps, pv, ph, mut vt) = self.ext_params(&m.params)?;
        for (n, d, h0) in extra_ps {
            ups(&mut ps, n.clone(), *d, *h0);
        }
        let (mut ds, mut eps, vs) = (self.ds.clone(), self.eps.clone(), self.merge_vs(&m.vocabs));
        let st_d = self.h_states(&m.states, &pv, &mut vt, hk)?;
        let (mut efs, mut et, mut ept, mut ape) = (
            Vec::new(),
            HashMap::new(),
            HashMap::new(),
            self.peffs.clone(),
        );
        for (i, ef) in m.effects.iter().enumerate() {
            et.insert(ef.name.clone(), i as u64);
            ept.insert(
                ef.name.clone(),
                ef.params.iter().map(|x| x.1.clone()).collect(),
            );
            efs.push((
                ef.name.clone(),
                h_eff_item(&ef.name, i as u64, &ef.params, &pv)?,
                0u8,
            ));
        }
        for ep in &m.externs {
            for ef in &ep.effects {
                if !ape.iter().any(|x| x.name == ef.name) {
                    ape.push(ef);
                }
            }
            let (d, h0) = self.h_ext(ep, &pv, &vt)?;
            ups(&mut eps, ep.name.clone(), d, h0);
        }
        for ef in &ape {
            ept.entry(ef.name.clone())
                .or_insert_with(|| ef.params.iter().map(|x| x.1.clone()).collect());
        }
        if !m.assumes.is_empty() {
            let nm = format!("{}_assumptions", m.name);
            let (d, h0) = self.h_ass(&nm, &m.assumes, &pv, &vt)?;
            ups(&mut eps, nm, d, h0);
        }
        let rh = CType::Real(None);
        for (v, rhs) in &m.odes {
            let (mut dc, mut h0) = (Ch::new("df"), 0u8);
            dc.s(&format!("__ode_{v}"));
            dc.u(0);
            dc.t(7);
            dc.i(0);
            dc.u(1);
            h_v3_expr(
                rhs,
                Some(&rh),
                &mut self.ctx(&pv, vt.clone()),
                &mut dc,
                &mut h0,
                0,
            )?;
            ds.push((format!("__ode_{v}"), dc.fin(), h0));
        }
        let mut h_c = Ch::new("hnds");
        h_c.u(m.handlers.len() as u64);
        for (ci, hm) in m.handlers.iter().enumerate() {
            self.h_handler(hm, ci as u64, &pv, &vt, &mut et, &ept, &mut h_c, hk)?;
        }
        append_effs(&mut efs, &mut et, &ape, &pv)?;
        h_hdr(c, hk, &m.name, &ps, &self.ss, &self.es, &ds, &vs);
        c.d(st_d);
        h_dig_list(c, hk, &efs);
        h_dig_list(c, hk, &eps);
        h_entropies(&m.entropies, &pv, c)?;
        self.h_invs(&m.invariants, &mut self.ctx(&pv, vt.clone()), c, hk)?;
        c.u(m.recovers.len() as u64);
        for (st, vh) in &m.recovers {
            c.u(*st);
            c.b(vh.is_some());
            if let Some(h) = vh {
                c.s(h);
            }
        }
        self.h_hypers(&m.hypers, &m.name, &pv, &vt, c, hk)?;
        c.d(h_c.fin());
        Ok(ph)
    }
}
fn st_words(t: &CType, pm: &HashMap<String, u64>, sms: &HashMap<&str, &StructM>, d: usize) -> u64 {
    if d > 16 {
        return 1;
    }
    match t.strip() {
        CType::Array(e, _, hi) => res_dim(hi, pm)
            .unwrap_or(1)
            .saturating_mul(st_words(e, pm, sms, d + 1))
            .max(1),
        CType::Bytes(Some((_, hi))) => res_dim(hi, pm).unwrap_or(1).div_ceil(8).max(1),
        CType::Bytes(None) => 128,
        CType::Map(_, v, _) | CType::Set(v, _) => 4u64.saturating_mul(st_words(v, pm, sms, d + 1)),
        CType::Option(e) => 1 + st_words(e, pm, sms, d + 1),
        CType::Result(ok, er) => {
            1 + st_words(ok, pm, sms, d + 1)
                .max(er.as_ref().map_or(1, |x| st_words(x, pm, sms, d + 1)))
        }
        CType::Named(n) => sms.get(n.as_str()).map_or(1, |s| {
            s.fields
                .iter()
                .map(|(_, f)| st_words(f, pm, sms, d + 1))
                .sum::<u64>()
                .max(1)
        }),
        _ => 1,
    }
}
fn mach_st_w(
    m: &BlockM,
    base_pv: &HashMap<String, u64>,
    ph: &HashMap<Digest, u64>,
    sms: &HashMap<&str, &StructM>,
) -> u64 {
    let pv: HashMap<_, _> = base_pv
        .iter()
        .map(|(k, v)| (k.clone(), *v))
        .chain(
            m.params
                .iter()
                .filter_map(|p| eval_u64(&p.val, ph).map(|v| (p.name.clone(), v))),
        )
        .collect();
    m.states.iter().map(|s| st_words(&s.ty, &pv, sms, 0)).sum()
}
fn prescan_vb<'a>(
    vb: &'a VocabM,
    t: &mut V3Top<'_>,
    sms: &mut HashMap<&'a str, &'a StructM>,
    ems: &mut HashMap<&'a str, &'a EnumM>,
) {
    for vi in &vb.items {
        match vi {
            VItem::Param(p) => {
                t.vt.insert(p.name.clone(), p.ty.clone());
            }
            VItem::Struct(s) => {
                sms.insert(&s.name, s);
                for (f, ty) in &s.fields {
                    t.sf.insert((s.name.clone(), f.clone()), ty.clone());
                }
            }
            VItem::Enum(e) => {
                ems.insert(&e.name, e);
            }
            VItem::Def(df) => {
                t.dr.insert(df.name.clone(), df.ret.clone());
                t.dp.insert(
                    df.name.clone(),
                    df.params.iter().map(|x| x.1.clone()).collect(),
                );
            }
            VItem::Ind(ind) => {
                t.dr.insert(ind.name.clone(), CType::Bool);
                t.dp.insert(
                    ind.name.clone(),
                    ind.params.iter().map(|x| x.1.clone()).collect(),
                );
            }
            _ => {}
        }
    }
}
fn hash_v3_spec(vs: &VerifiedSpec) -> Result<(Digest, Digest, u8), String> {
    if !vs.is_v3 {
        return Err("v2 spec cannot bind to ExtSpec".into());
    }
    let (mut top, mut sms, mut ems) = (
        V3Top {
            pv: HashMap::new(),
            ph: HashMap::new(),
            ps: Vec::new(),
            ss: Vec::new(),
            es: Vec::new(),
            ds: Vec::new(),
            vs: Vec::new(),
            eps: Vec::new(),
            peffs: Vec::new(),
            vinvs: Vec::new(),
            vt: HashMap::new(),
            dr: HashMap::new(),
            dp: HashMap::new(),
            sf: HashMap::new(),
            hps: HashMap::new(),
            machs: HashMap::new(),
        },
        HashMap::new(),
        HashMap::new(),
    );
    for ev in &vs.evs {
        prescan_vb(ev, &mut top, &mut sms, &mut ems);
    }
    for it in &vs.pf.items {
        match it {
            TopAst::Param(p, _) => {
                top.vt.insert(p.name.clone(), p.ty.clone());
            }
            TopAst::Struct(s, _) => {
                sms.insert(&s.name, s);
                for (f, ty) in &s.fields {
                    top.sf.insert((s.name.clone(), f.clone()), ty.clone());
                }
            }
            TopAst::Enum(e, _) => {
                ems.insert(&e.name, e);
            }
            TopAst::Def(df, _) => {
                top.dr.insert(df.name.clone(), df.ret.clone());
                top.dp.insert(
                    df.name.clone(),
                    df.params.iter().map(|x| x.1.clone()).collect(),
                );
            }
            TopAst::Ind(ind, _) => {
                top.dr.insert(ind.name.clone(), CType::Bool);
                top.dp.insert(
                    ind.name.clone(),
                    ind.params.iter().map(|x| x.1.clone()).collect(),
                );
            }
            TopAst::Vocab(vn, _) => {
                if let Some(vb) = vs.pf.inline_vocabs.get(vn) {
                    prescan_vb(vb, &mut top, &mut sms, &mut ems);
                }
            }
            _ => {}
        }
    }
    for ev in &vs.evs {
        top.collect_vb(ev)?;
    }
    for it in &vs.pf.items {
        match it {
            TopAst::Import(n, al, _) | TopAst::UseVocab(n, al, _) => {
                pu_s(&mut top.vs, fmt_uv(n, al))
            }
            TopAst::Strat(l, _) => ups(
                &mut top.ps,
                "__stratified_level".into(),
                h_param_raw(
                    "__stratified_level",
                    |c| {
                        c.t(18);
                        c.u(*l);
                        Ok(())
                    },
                    |c| {
                        c.t(0);
                        c.u(*l);
                        Ok(())
                    },
                )?,
                0,
            ),
            TopAst::Param(p, _) => {
                let (d, hk) = top.h_param(p, &top.pv, &top.vt)?;
                if matches!(p.ty, CType::U64)
                    && let Some(v) = eval_u64(&p.val, &top.ph)
                {
                    top.pv.insert(p.name.clone(), v);
                    top.ph.insert(h(&p.name), v);
                }
                ups(&mut top.ps, p.name.clone(), d, hk);
            }
            TopAst::Principal(pn, cnt, _) => {
                let (v, nm) = (
                    match cnt {
                        Some(dm) => res_dim(dm, &top.pv)?,
                        None => 1,
                    },
                    format!("__principal_{pn}"),
                );
                ups(
                    &mut top.ps,
                    nm.clone(),
                    h_param_raw(
                        &nm,
                        |c| {
                            c.t(0);
                            Ok(())
                        },
                        |c| {
                            c.t(0);
                            c.u(v);
                            Ok(())
                        },
                    )?,
                    0,
                );
            }
            TopAst::Struct(s, _) => ups(&mut top.ss, s.name.clone(), h_struct_item(s, &top.pv)?, 0),
            TopAst::Enum(e, _) => ups(&mut top.es, e.name.clone(), h_enum_item(e, &top.pv)?, 0),
            TopAst::Def(df, _) => {
                let (d, hk) = top.h_def(df)?;
                ups(&mut top.ds, df.name.clone(), d, hk);
            }
            TopAst::Ind(ind, _) => {
                let (d, hk) = top.h_ind(ind)?;
                ups(&mut top.ds, ind.name.clone(), d, hk);
            }
            TopAst::Ext(ep, _) => {
                for ef in &ep.effects {
                    if !top.peffs.iter().any(|x| x.name == ef.name) {
                        top.peffs.push(ef);
                    }
                }
                let (d, hk) = top.h_ext(ep, &top.pv, &top.vt)?;
                ups(&mut top.eps, ep.name.clone(), d, hk);
            }
            TopAst::Vocab(vn, _) => {
                if let Some(vb) = vs.pf.inline_vocabs.get(vn) {
                    top.collect_vb(vb)?;
                }
            }
            TopAst::Hyper(tgt, hb, _) => top.hps.entry(tgt.as_str()).or_default().push(hb),
            TopAst::Block(bi) if vs.pf.blocks[*bi].tag == 4 => {
                top.machs
                    .insert(vs.pf.blocks[*bi].name.as_str(), &vs.pf.blocks[*bi]);
            }
            _ => {}
        }
    }
    let pb = [7u64, 4, 5, 111, 8, 6, 3]
        .into_iter()
        .find_map(|tg| vs.pf.blocks.iter().find(|b| b.tag == tg))
        .ok_or("no v3 primary block")?;
    let (mut sc, mut hk, mut alens, mut lph, mut rep_n) =
        (Ch::new("ext"), 0u8, HashMap::new(), top.ph.clone(), 1u64);
    match pb.tag {
        3 => {
            sc.t(0);
            let (ps, pv, ph, mut vt) = top.ext_params(&pb.params)?;
            lph = ph;
            h_hdr(
                &mut sc,
                &mut hk,
                &pb.name,
                &ps,
                &top.ss,
                &top.es,
                &top.ds,
                &top.merge_vs(&pb.vocabs),
            );
            sc.u(pb.inputs.len() as u64);
            let mut fa = None;
            for (n, t) in &pb.inputs {
                if let Some(b) = ty_bnds(t, &lph) {
                    alens.insert(h(n), b);
                    if fa.is_none() {
                        fa = Some(b.1);
                    }
                }
                vt.insert(n.clone(), t.clone());
                sc.s(n);
                h_v3_ty(t, &pv, &mut sc, 0)?;
            }
            rep_n = fa.unwrap_or(1);
            sc.u(pb.outputs.len() as u64);
            for (n, t) in &pb.outputs {
                vt.insert(n.clone(), t.clone());
                sc.s(n);
                h_v3_ty(t, &pv, &mut sc, 0)?;
            }
            h_entropies(&pb.entropies, &pv, &mut sc)?;
            let mut ctx = top.ctx(&pv, vt.clone());
            for ls in [&pb.requires, &pb.ensures] {
                sc.u(ls.len() as u64);
                for x in ls {
                    h_v3_expr(x, None, &mut ctx, &mut sc, &mut hk, 0)?;
                }
            }
            sc.u(match pb.tie.as_str() {
                "smallest_index" => 1,
                "largest_index" => 2,
                _ => 0,
            });
            top.h_hypers(&pb.hypers, &pb.name, &pv, &vt, &mut sc, &mut hk)?;
        }
        4 => {
            sc.t(1);
            lph = top.h_mach(pb, &[], &mut sc, &mut hk)?;
            rep_n = mach_st_w(pb, &top.pv, &lph, &sms);
        }
        5 => {
            sc.t(2);
            let (ps, pv, ph, mut vt) = top.ext_params(&pb.params)?;
            lph = ph;
            h_hdr(
                &mut sc,
                &mut hk,
                &pb.name,
                &ps,
                &top.ss,
                &top.es,
                &top.ds,
                &top.merge_vs(&pb.vocabs),
            );
            sc.d(top.h_states(&pb.states, &pv, &mut vt, &mut hk)?);
            rep_n = pb
                .states
                .iter()
                .map(|s| st_words(&s.ty, &pv, &sms, 0))
                .sum();
            sc.u(pb.inputs.len() as u64);
            for (n, t) in &pb.inputs {
                if let Some(b) = ty_bnds(t, &lph) {
                    alens.insert(h(n), b);
                }
                vt.insert(n.clone(), t.clone());
                sc.s(n);
                h_v3_ty(t, &pv, &mut sc, 0)?;
            }
            sc.u(pb.outputs.len() as u64);
            for (n, t) in &pb.outputs {
                vt.insert(n.clone(), t.clone());
                sc.s(n);
                h_v3_ty(t, &pv, &mut sc, 0)?;
            }
            h_entropies(&pb.entropies, &pv, &mut sc)?;
            let mut ctx = top.ctx(&pv, vt.clone());
            top.h_invs(&pb.invariants, &mut ctx, &mut sc, &mut hk)?;
            let (mut et, ept) = (
                HashMap::new(),
                top.peffs
                    .iter()
                    .map(|e| {
                        (
                            e.name.clone(),
                            e.params.iter().map(|x| x.1.clone()).collect(),
                        )
                    })
                    .collect(),
            );
            let mut cctx = top.ctx(&pv, vt.clone());
            sc.u(pb.chunk_stmts.len() as u64);
            for x in &pb.chunk_stmts {
                h_v3_stmt(
                    x,
                    &mut cctx,
                    &mut et,
                    &ept,
                    pb.outputs.first().map(|x| &x.1),
                    &mut sc,
                    &mut hk,
                    0,
                )?;
            }
            for ls in [&pb.requires, &pb.ensures] {
                sc.u(ls.len() as u64);
                for x in ls {
                    h_v3_expr(x, None, &mut ctx, &mut sc, &mut hk, 0)?;
                }
            }
            top.h_hypers(&pb.hypers, &pb.name, &pv, &vt, &mut sc, &mut hk)?;
            sc.b(pb.within.is_some());
        }
        6 => {
            sc.t(3);
            let (ps, pv, ph, mut vt) = top.ext_params(&pb.params)?;
            lph = ph;
            let (mut ds, lhs, rhs) = (
                top.ds.clone(),
                pb.inputs.first().ok_or("rel lhs")?,
                pb.inputs.get(1).ok_or("rel rhs")?,
            );
            if let Some(b) = ty_bnds(&lhs.1, &lph) {
                alens.insert(h(&lhs.0), b);
                rep_n = b.1;
            }
            if let Some(b) = ty_bnds(&rhs.1, &lph) {
                alens.insert(h(&rhs.0), b);
            }
            vt.insert(lhs.0.clone(), lhs.1.clone());
            vt.insert(rhs.0.clone(), rhs.1.clone());
            top.push_hyper_defs("__relate_hyper", &pb.hypers, &pb.name, &pv, &vt, &mut ds)?;
            h_hdr(
                &mut sc,
                &mut hk,
                &pb.name,
                &ps,
                &top.ss,
                &top.es,
                &ds,
                &top.merge_vs(&pb.vocabs),
            );
            sc.s(&lhs.0);
            h_v3_ty(&lhs.1, &pv, &mut sc, 0)?;
            sc.s(&rhs.0);
            h_v3_ty(&rhs.1, &pv, &mut sc, 0)?;
            let mut ctx = top.ctx(&pv, vt);
            for ls in [&pb.requires, &pb.ensures] {
                sc.u(ls.len() as u64);
                for x in ls {
                    h_v3_expr(x, None, &mut ctx, &mut sc, &mut hk, 0)?;
                }
            }
            sc.u(pb.roundtrips.len() as u64);
            for (rn, re) in &pb.roundtrips {
                sc.s(rn);
                h_v3_expr(re, None, &mut ctx, &mut sc, &mut hk, 0)?;
            }
        }
        111 => {
            sc.t(4);
            let (ps, pv, ph, mut vt) = top.ext_params(&pb.params)?;
            lph = ph;
            let st_d = top.h_states(&pb.states, &pv, &mut vt, &mut hk)?;
            rep_n = pb
                .states
                .iter()
                .map(|s| st_words(&s.ty, &pv, &sms, 0))
                .sum();
            let mut ds = top.ds.clone();
            top.push_hyper_defs("__protocol_hyper", &pb.hypers, &pb.name, &pv, &vt, &mut ds)?;
            let (mut efs, mut et, mut ept) = (Vec::new(), HashMap::new(), HashMap::new());
            for (i, ef) in pb.effects.iter().enumerate() {
                et.insert(ef.name.clone(), i as u64);
                ept.insert(
                    ef.name.clone(),
                    ef.params.iter().map(|x| x.1.clone()).collect(),
                );
                efs.push((
                    ef.name.clone(),
                    h_eff_item(&ef.name, i as u64, &ef.params, &pv)?,
                    0u8,
                ));
            }
            for ef in &top.peffs {
                ept.entry(ef.name.clone())
                    .or_insert_with(|| ef.params.iter().map(|x| x.1.clone()).collect());
            }
            let mut h_c = Ch::new("hnds");
            h_c.u(pb.handlers.len() as u64);
            for (ci, hm) in pb.handlers.iter().enumerate() {
                top.h_handler(hm, ci as u64, &pv, &vt, &mut et, &ept, &mut h_c, &mut hk)?;
            }
            append_effs(&mut efs, &mut et, &top.peffs, &pv)?;
            h_hdr(
                &mut sc,
                &mut hk,
                &pb.name,
                &ps,
                &top.ss,
                &top.es,
                &ds,
                &top.merge_vs(&pb.vocabs),
            );
            sc.u(pb.roles.len() as u64);
            for r in &pb.roles {
                sc.s(r);
            }
            sc.d(st_d);
            h_dig_list(&mut sc, &mut hk, &efs);
            top.h_invs(&pb.invariants, &mut top.ctx(&pv, vt), &mut sc, &mut hk)?;
            sc.d(h_c.fin());
        }
        7 => {
            sc.t(5);
            let (mut ps, mut ds, vs_l, mut vt, mut ch_ids) = (
                top.ps.clone(),
                top.ds.clone(),
                top.merge_vs(&pb.vocabs),
                top.vt.clone(),
                HashMap::new(),
            );
            for (pn, cnt) in &pb.principals {
                let (v, nm) = (
                    match cnt {
                        Some(dm) => res_dim(dm, &top.pv)?,
                        None => 1,
                    },
                    format!("__principal_{pn}"),
                );
                ups(
                    &mut ps,
                    nm.clone(),
                    h_param_raw(
                        &nm,
                        |c| {
                            c.t(0);
                            Ok(())
                        },
                        |c| {
                            c.t(0);
                            c.u(v);
                            Ok(())
                        },
                    )?,
                    0,
                );
            }
            if let Some(ref fm) = pb.fault_model {
                let cd = match fm.as_str() {
                    "crash_stop" => 0,
                    "crash_recovery" => 1,
                    _ => 2,
                };
                ups(
                    &mut ps,
                    "__fault_model".into(),
                    h_param_raw(
                        "__fault_model",
                        |c| {
                            c.t(0);
                            Ok(())
                        },
                        |c| {
                            c.t(0);
                            c.u(cd);
                            Ok(())
                        },
                    )?,
                    0,
                );
            }
            if let Some(ref nm) = pb.net_model {
                let cd = match nm.as_str() {
                    "synchronous" => 0,
                    "partial_synchrony" => 1,
                    _ => 2,
                };
                ups(
                    &mut ps,
                    "__network_model".into(),
                    h_param_raw(
                        "__network_model",
                        |c| {
                            c.t(0);
                            Ok(())
                        },
                        |c| {
                            c.t(0);
                            c.u(cd);
                            Ok(())
                        },
                    )?,
                    0,
                );
            }
            for (i, &(f, t)) in pb.at_most.iter().enumerate() {
                let nm = format!("__at_most_{i}");
                ups(
                    &mut ps,
                    nm.clone(),
                    h_param_raw(
                        &nm,
                        |c| {
                            c.t(3);
                            Ok(())
                        },
                        |c| {
                            c.t(9);
                            c.t(13);
                            c.t(0);
                            c.u(f);
                            c.t(0);
                            c.u(t);
                            Ok(())
                        },
                    )?,
                    0,
                );
            }
            for (ac, cn, ty, ms) in &pb.channels {
                let mut mk = if *ac { 16u64 } else { 0 };
                for m in ms {
                    mk |= match m.as_str() {
                        "lossy" => 1,
                        "duplicating" => 2,
                        "reordering" => 4,
                        "reliable" => 8,
                        _ => 0,
                    };
                }
                let ct = CType::Chan(Box::new(ty.clone()));
                ch_ids.insert(cn.clone(), (mk, ct.clone()));
                vt.insert(cn.clone(), ct);
                let nm = format!("__channel_{cn}");
                ups(
                    &mut ps,
                    nm.clone(),
                    h_param_raw(
                        &nm,
                        |c| {
                            c.t(20);
                            h_v3_ty(ty, &top.pv, c, 0)
                        },
                        |c| {
                            c.t(0);
                            c.u(mk);
                            Ok(())
                        },
                    )?,
                    0,
                );
            }
            for (i, (cn, ty)) in pb.new_chans.iter().enumerate() {
                let ct = CType::Chan(Box::new(ty.clone()));
                ch_ids.insert(cn.clone(), (i as u64, ct.clone()));
                vt.insert(cn.clone(), ct);
                let nm = format!("__new_channel_{cn}");
                ups(
                    &mut ps,
                    nm.clone(),
                    h_param_raw(
                        &nm,
                        |c| {
                            c.t(20);
                            h_v3_ty(ty, &top.pv, c, 0)
                        },
                        |c| {
                            c.t(0);
                            c.u(i as u64);
                            Ok(())
                        },
                    )?,
                    0,
                );
            }
            for (i, rf) in pb.refines.iter().enumerate() {
                let nm = format!("__refines_{i}");
                ups(
                    &mut ps,
                    nm.clone(),
                    h_param_raw(
                        &nm,
                        |c| {
                            c.t(8);
                            c.u(0);
                            c.u(rf.len() as u64);
                            Ok(())
                        },
                        |c| {
                            c.t(5);
                            c.s(rf);
                            Ok(())
                        },
                    )?,
                    0,
                );
            }
            for (pn, up, ue) in &pb.utilities {
                let (mut dc, mut h0, mut uvt) = (Ch::new("df"), 0u8, vt.clone());
                let nm = format!("__utility_{pn}");
                dc.s(&nm);
                dc.u(up.len() as u64);
                for (n, t) in up {
                    dc.s(n);
                    h_v3_ty(t, &top.pv, &mut dc, 0)?;
                    uvt.insert(n.clone(), t.clone());
                }
                dc.t(0);
                h_v3_expr(ue, None, &mut top.ctx(&top.pv, uvt), &mut dc, &mut h0, 0)?;
                ds.push((nm, dc.fin(), h0));
            }
            top.push_hyper_defs(
                "__compose_hyper",
                &pb.hypers,
                &pb.name,
                &top.pv,
                &vt,
                &mut ds,
            )?;
            let (mut af, mut chs, mut seen_al, mut tw) =
                (HashMap::new(), Vec::new(), HashSet::new(), 0u64);
            for (al, mn) in &pb.uses {
                let m = *top.machs.get(mn.as_str()).ok_or("unknown child")?;
                for st in &m.states {
                    af.insert((al.clone(), st.name.clone()), st.ty.clone());
                }
                let mut mc = Ch::new("ch_m");
                let mph = top.h_mach(m, &[], &mut mc, &mut hk)?;
                tw += mach_st_w(m, &top.pv, &mph, &sms);
                seen_al.insert(al.clone());
                chs.push((al.clone(), mc.fin()));
            }
            for (al, mn, args) in &pb.spawns {
                let m = *top.machs.get(mn.as_str()).ok_or("unknown spawn")?;
                for st in &m.states {
                    af.insert((al.clone(), st.name.clone()), st.ty.clone());
                }
                let mut eps = Vec::new();
                if !args.is_empty() {
                    let mut ctx = top.ctx(&top.pv, vt.clone());
                    for (ai, arg) in args.iter().enumerate() {
                        let (nm, mut pc, mut h0) =
                            (format!("__spawn_arg_{ai}"), Ch::new("pa"), 0u8);
                        pc.s(&nm);
                        if let CExpr::Var(vn) = arg
                            && let Some((cid, cty)) = ch_ids.get(vn)
                        {
                            h_v3_ty(cty, &top.pv, &mut pc, 0)?;
                            pc.t(0);
                            pc.u(*cid);
                        } else {
                            let inf = ctx.infer(arg, 0);
                            if let Some(ref t) = inf {
                                h_v3_ty(t, &top.pv, &mut pc, 0)?;
                            } else {
                                pc.t(0);
                            }
                            h_v3_expr(arg, inf.as_ref(), &mut ctx, &mut pc, &mut h0, 0)?;
                        }
                        eps.push((nm, pc.fin(), h0));
                    }
                }
                if seen_al.insert(al.clone()) {
                    let mut mc = Ch::new("ch_m");
                    let mph = top.h_mach(m, &eps, &mut mc, &mut hk)?;
                    tw += mach_st_w(m, &top.pv, &mph, &sms);
                    chs.push((al.clone(), mc.fin()));
                }
            }
            rep_n = tw;
            sc.s(&pb.name);
            sc.b(pb.is_async);
            for l in [&ps, &top.ss, &top.es, &ds] {
                h_dig_list(&mut sc, &mut hk, l);
            }
            sc.u(vs_l.len() as u64);
            for v in &vs_l {
                sc.s(v);
                if PHYS_VOCABS.contains(&v.as_str()) {
                    hk |= 1;
                }
            }
            sc.u(chs.len() as u64);
            for (al, d) in chs {
                sc.s(&al);
                sc.d(d);
            }
            sc.u(pb.spawns.len() as u64);
            for (al, mn, _) in &pb.spawns {
                sc.s(al);
                sc.s(mn);
            }
            sc.u(pb.routes.len() as u64);
            for r in &pb.routes {
                sc.s(&r.src_al);
                sc.s(&r.src_eff);
                sc.s(&r.dst_al);
                sc.s(&r.dst_h);
                sc.u(r.dst_as.len() as u64);
                for a in &r.dst_as {
                    sc.u(r.src_ps.iter().position(|p| p == a).ok_or("v3 rarg")? as u64);
                }
            }
            sc.u(pb.exp_hands.len() as u64);
            for (ci, eh) in pb.exp_hands.iter().enumerate() {
                sc.s(&eh.name);
                sc.u(ci as u64);
                sc.u(eh.params.len() as u64);
                for (n, t) in &eh.params {
                    sc.s(n);
                    h_v3_ty(t, &top.pv, &mut sc, 0)?;
                }
                sc.s(&eh.dst_al);
                sc.s(&eh.dst_h);
                sc.u(eh.dst_as.len() as u64);
                for a in &eh.dst_as {
                    sc.t(6);
                    sc.s(a);
                }
            }
            sc.u(pb.exp_effs.len() as u64);
            for ee in &pb.exp_effs {
                sc.s(&ee.src_al);
                sc.s(&ee.src_eff);
                sc.s(&ee.ext_name);
            }
            let mut ctx = V3E {
                pm: &top.pv,
                runs: &[],
                vt,
                dr: &top.dr,
                dp: &top.dp,
                sf: &top.sf,
                af,
            };
            top.h_invs(&pb.invariants, &mut ctx, &mut sc, &mut hk)?;
            sc.u(pb.comp_ensures.len() as u64);
            for ce in &pb.comp_ensures {
                match ce {
                    CompEnsM::IncComp(p) => {
                        sc.t(18);
                        sc.s("incentive_compatible");
                        sc.u(1);
                        sc.t(6);
                        sc.s(p);
                    }
                    CompEnsM::Nash => {
                        sc.t(18);
                        sc.s("nash_equilibrium");
                        sc.u(0);
                    }
                    CompEnsM::Account(p, e) => {
                        sc.t(18);
                        sc.s("accountable");
                        sc.u(2);
                        sc.t(6);
                        sc.s(p);
                        h_v3_expr(e, None, &mut ctx, &mut sc, &mut hk, 0)?;
                    }
                    CompEnsM::Expr(e) => h_v3_expr(e, None, &mut ctx, &mut sc, &mut hk, 0)?,
                }
            }
            sc.u(pb.max_hops.unwrap_or(8));
        }
        8 => {
            sc.t(6);
            hk |= 2;
            let (mut ps, pv, ph, mut vt) = top.ext_params(&pb.params)?;
            lph = ph;
            let mut es = top.es.clone();
            for en in &pb.enums {
                ems.insert(&en.name, en);
                ups(&mut es, en.name.clone(), h_enum_item(en, &pv)?, 0);
            }
            if let Some((_, sp, _)) = pb.pops.first()
                && let Some(pos) = es.iter().position(|e| e.0 == *sp)
                && pos > 0
            {
                let x = es.remove(pos);
                es.insert(0, x);
            }
            let (mut pops, mut pw) = (Vec::new(), 0u64);
            for (pn, sp, cap) in &pb.pops {
                vt.insert(pn.clone(), CType::Bag(sp.clone(), cap.clone()));
                pw += ems
                    .get(sp.as_str())
                    .map_or(1, |e| e.variants.len().max(1) as u64);
                let cv = if let Some(c) = cap {
                    let (v, nm) = (res_dim(c, &pv)?, format!("__pop_cap_{pn}"));
                    ups(
                        &mut ps,
                        nm.clone(),
                        h_param_raw(
                            &nm,
                            |c| {
                                c.t(0);
                                Ok(())
                            },
                            |c| {
                                c.t(0);
                                c.u(v);
                                Ok(())
                            },
                        )?,
                        0,
                    );
                    v
                } else {
                    1
                };
                pops.push((pn.clone(), cv));
            }
            let st_d = top.h_states(&pb.states, &pv, &mut vt, &mut hk)?;
            rep_n = pw
                + pb.states
                    .iter()
                    .map(|s| st_words(&s.ty, &pv, &sms, 0))
                    .sum::<u64>();
            h_hdr(
                &mut sc,
                &mut hk,
                &pb.name,
                &ps,
                &top.ss,
                &es,
                &top.ds,
                &top.merge_vs(&pb.vocabs),
            );
            sc.u(pops.len() as u64);
            for (pn, cv) in pops {
                sc.s(&pn);
                sc.u(cv);
            }
            sc.u(pb.rules.len() as u64);
            for r in &pb.rules {
                for ls in [&r.reactants, &r.products] {
                    sc.u(ls.len() as u64);
                    for x in ls {
                        sc.s(x);
                    }
                }
                sc.i(r.rate.0 as i64);
                sc.u(r.rate.1);
            }
            sc.d(st_d);
            let mut ctx = top.ctx(&pv, vt.clone());
            top.h_invs(&pb.invariants, &mut ctx, &mut sc, &mut hk)?;
            sc.u(pb.ensures.len() as u64);
            for x in &pb.ensures {
                h_v3_expr(x, None, &mut ctx, &mut sc, &mut hk, 0)?;
            }
            let (mut et, ept, mut h_c) = (HashMap::new(), HashMap::new(), Ch::new("hnds"));
            h_c.u(pb.handlers.len() as u64);
            for (ci, hm) in pb.handlers.iter().enumerate() {
                top.h_handler(hm, ci as u64, &pv, &vt, &mut et, &ept, &mut h_c, &mut hk)?;
            }
            sc.d(h_c.fin());
        }
        _ => return Err("bad v3 tag".into()),
    }
    let (mut enc, mut dec, mut exp_b) = (None, None, None);
    for bc in pb.budgets.iter().chain(
        vs.pf
            .deploys
            .iter()
            .find(|d| d.name == pb.name)
            .into_iter()
            .flat_map(|d| d.budgets.iter()),
    ) {
        match bc {
            BClause::DirSteps(dir, ts) => {
                let b = lower_bterms(ts, &lph, &alens);
                if matches!(dir.as_str(), "encode" | "forward") {
                    enc = Some(b);
                } else if matches!(dir.as_str(), "decode" | "inverse") {
                    dec = Some(b);
                }
            }
            BClause::ExpSteps(ts) => exp_b = Some(lower_bterms(ts, &lph, &alens)),
            _ => {}
        }
    }
    let (en, ed) = if let Some(eb) = exp_b {
        let ld = eb.ld.max(1) as u128;
        let nl = (eb.lm as u128)
            .saturating_mul(nlog2(rep_n) as u128)
            .saturating_add(
                (eb.qm as u128).saturating_mul((rep_n as u128).saturating_mul(rep_n as u128)),
            )
            .saturating_add(eb.cv as u128);
        let rn = (eb.ln as u128)
            .saturating_mul(rep_n as u128)
            .saturating_add(nl.saturating_mul(ld));
        if rn == 0 {
            (Some(1), Some(1))
        } else {
            let g = gcd(rn, ld).max(1);
            (
                Some((rn / g).min(u64::MAX as u128) as u64),
                Some((ld / g).max(1).min(u64::MAX as u128) as u64),
            )
        }
    } else {
        (None, None)
    };
    let mut dc = Ch::new("dep");
    dc.b5(vs.pbud);
    dc.u(vs.peff);
    dc.ob5(vs.sw5);
    dc.ob5(enc);
    dc.ob5(dec);
    dc.ou(en);
    dc.ou(ed);
    dc.ob5(exp_b);
    Ok((sc.fin(), dc.fin(), hk))
}
// 4. Lean NDJSON `ExtSpec` + `DeployBudgetExtSpec` + `DomainHooks` Streaming Hasher
fn es_var<'a>(s: &'a [String], ty: &str) -> Result<&'a str, String> {
    (s.len() == 5
        && s[0] == "WrelaCore"
        && s[1] == "Constitution"
        && s[2] == "ExtendedSpec"
        && s[3] == ty)
        .then_some(s[4].as_str())
        .ok_or_else(|| format!("expected {EPFX}{ty}, got {}", s.join(".")))
}
fn hl_list(
    g: &ParsedExportGraph,
    eid: u64,
    c: &mut Ch,
    mut f: impl FnMut(u64, &mut Ch) -> Result<(), String>,
) -> Result<(), String> {
    let l = lean_list(g, eid)?;
    c.u(l.len() as u64);
    for x in l {
        f(x, c)?;
    }
    Ok(())
}
fn hl_strs(g: &ParsedExportGraph, eid: u64, c: &mut Ch) -> Result<(), String> {
    hl_list(g, eid, c, |x, c| {
        c.s(lean_str(g, x)?);
        Ok(())
    })
}
fn hl_ty(g: &ParsedExportGraph, eid: u64, c: &mut Ch, d: usize) -> Result<(), String> {
    if d > MAX_D {
        return Err("lean ty depth".into());
    }
    let (s, a) = sp_any(g, eid)?;
    match (es_var(&s, "ExtType")?, a.as_slice()) {
        ("u64" | "i64" | "u8" | "bool" | "unit" | "rat", []) => c.t(match s[4].as_str() {
            "u64" => 0,
            "i64" => 1,
            "u8" => 2,
            "bool" => 3,
            "unit" => 4,
            _ => 5,
        }),
        ("fixed" | "bitset" | "entropy" | "specLevel", [x]) => {
            c.t(match s[4].as_str() {
                "fixed" => 6,
                "bitset" => 10,
                "entropy" => 16,
                _ => 18,
            });
            c.u(lean_nat(g, *x)?);
        }
        ("realEps", [n, dn]) => {
            c.t(7);
            c.i(lean_i64(g, *n)?);
            c.u(lean_nat(g, *dn)?);
        }
        ("bytes", [a, b]) => {
            c.t(8);
            c.u(lean_nat(g, *a)?);
            c.u(lean_nat(g, *b)?);
        }
        ("array", [e, a, b]) => {
            c.t(9);
            hl_ty(g, *e, c, d + 1)?;
            c.u(lean_nat(g, *a)?);
            c.u(lean_nat(g, *b)?);
        }
        ("map" | "result", [x, y]) => {
            c.t(if s[4] == "map" { 11 } else { 14 });
            hl_ty(g, *x, c, d + 1)?;
            hl_ty(g, *y, c, d + 1)?;
        }
        ("set" | "option" | "dist" | "bag" | "chan", [e]) => {
            c.t(match s[4].as_str() {
                "set" => 12,
                "option" => 13,
                "dist" => 17,
                "bag" => 19,
                _ => 20,
            });
            hl_ty(g, *e, c, d + 1)?;
        }
        ("named", [n]) => {
            c.t(15);
            c.s(lean_str(g, *n)?);
        }
        ("graded", [ln, sc, e]) => {
            c.t(21);
            c.b(lean_bool(g, *ln)?);
            c.b(if expr_is_const(g, *sc, &format!("{EPFX}ExtSecrecy.sec")) {
                true
            } else if expr_is_const(g, *sc, &format!("{EPFX}ExtSecrecy.pub")) {
                false
            } else {
                return Err("ExtSecrecy".into());
            });
            hl_ty(g, *e, c, d + 1)?;
        }
        (v, _) => return Err(format!("bad ExtType.{v}")),
    }
    Ok(())
}
fn hl_expr(g: &ParsedExportGraph, eid: u64, c: &mut Ch, d: usize) -> Result<(), String> {
    if d > MAX_D {
        return Err("lean expr depth".into());
    }
    let (s, a) = sp_any(g, eid)?;
    match (es_var(&s, "ExtExpr")?, a.as_slice()) {
        ("u64Lit", [x]) => {
            c.t(0);
            c.u(lean_u64(g, *x)?);
        }
        ("i64Lit", [x]) => {
            c.t(1);
            c.i(lean_i64(g, *x)?);
        }
        ("ratLit", [n, dn]) => {
            c.t(2);
            c.i(lean_i64(g, *n)?);
            c.u(lean_nat(g, *dn)?);
        }
        ("boolLit", [b]) => {
            c.t(3);
            c.b(lean_bool(g, *b)?);
        }
        ("unitLit", []) => c.t(4),
        ("strLit" | "var", [x]) => {
            c.t(if s[4] == "strLit" { 5 } else { 6 });
            c.s(lean_str(g, *x)?);
        }
        ("old" | "len", [x]) => {
            c.t(if s[4] == "old" { 7 } else { 14 });
            hl_expr(g, *x, c, d + 1)?;
        }
        ("unOp", [op, x]) => {
            let (os, oa) = sp_any(g, *op)?;
            if !oa.is_empty() {
                return Err("ExtUnOp".into());
            }
            c.t(8);
            c.t(match es_var(&os, "ExtUnOp")? {
                "not" => 0,
                "neg" => 1,
                "bitNot" => 2,
                _ => return Err("ExtUnOp".into()),
            });
            hl_expr(g, *x, c, d + 1)?;
        }
        ("binOp", [op, l, r]) => {
            let (os, oa) = sp_any(g, *op)?;
            if !oa.is_empty() {
                return Err("ExtBinOp".into());
            }
            c.t(9);
            c.t(match es_var(&os, "ExtBinOp")? {
                "add" => 0,
                "sub" => 1,
                "mul" => 2,
                "div" => 3,
                "rem" => 4,
                "bitAnd" => 5,
                "bitOr" => 6,
                "bitXor" => 7,
                "shl" => 8,
                "shr" => 9,
                "eq" => 10,
                "ne" => 11,
                "lt" => 12,
                "le" => 13,
                "gt" => 14,
                "ge" => 15,
                "and" => 16,
                "or" => 17,
                "implies" => 18,
                "iff" => 19,
                _ => return Err("ExtBinOp".into()),
            });
            hl_expr(g, *l, c, d + 1)?;
            hl_expr(g, *r, c, d + 1)?;
        }
        ("ite", [cd, t, e]) => {
            c.t(10);
            hl_expr(g, *cd, c, d + 1)?;
            hl_expr(g, *t, c, d + 1)?;
            hl_expr(g, *e, c, d + 1)?;
        }
        ("letIn" | "causalDo", [n, x, y]) => {
            c.t(if s[4] == "letIn" { 11 } else { 25 });
            c.s(lean_str(g, *n)?);
            hl_expr(g, *x, c, d + 1)?;
            hl_expr(g, *y, c, d + 1)?;
        }
        ("index", [b, i]) => {
            c.t(12);
            hl_expr(g, *b, c, d + 1)?;
            hl_expr(g, *i, c, d + 1)?;
        }
        ("field", [b, f]) => {
            c.t(13);
            hl_expr(g, *b, c, d + 1)?;
            c.s(lean_str(g, *f)?);
        }
        ("structLit", [n, fs]) => {
            c.t(15);
            c.s(lean_str(g, *n)?);
            hl_list(g, *fs, c, |x, c| {
                let (k, v) = lean_prod(g, x)?;
                c.s(lean_str(g, k)?);
                hl_expr(g, v, c, d + 1)
            })?;
        }
        ("arrayLit", [xs]) => {
            c.t(16);
            hl_list(g, *xs, c, |x, c| hl_expr(g, x, c, d + 1))?;
        }
        ("enumLit", [en, va, xs]) => {
            c.t(17);
            c.s(lean_str(g, *en)?);
            c.s(lean_str(g, *va)?);
            hl_list(g, *xs, c, |x, c| hl_expr(g, x, c, d + 1))?;
        }
        ("call", [n, xs]) => {
            c.t(18);
            c.s(lean_str(g, *n)?);
            hl_list(g, *xs, c, |x, c| hl_expr(g, x, c, d + 1))?;
        }
        ("forallRange" | "existsRange" | "sumRange" | "countRange", [v, l, h, b]) => {
            c.t(match s[4].as_str() {
                "forallRange" => 19,
                "existsRange" => 20,
                "sumRange" => 21,
                _ => 22,
            });
            c.s(lean_str(g, *v)?);
            hl_expr(g, *l, c, d + 1)?;
            hl_expr(g, *h, c, d + 1)?;
            hl_expr(g, *b, c, d + 1)?;
        }
        ("forallTyped" | "existsTyped", [v, ty, b]) => {
            c.t(if s[4] == "forallTyped" { 23 } else { 24 });
            c.s(lean_str(g, *v)?);
            hl_ty(g, *ty, c, 0)?;
            hl_expr(g, *b, c, d + 1)?;
        }
        ("hyperField", [r, f]) => {
            c.t(26);
            c.s(lean_str(g, *r)?);
            c.s(lean_str(g, *f)?);
        }
        (v, _) => return Err(format!("bad ExtExpr.{v}")),
    }
    Ok(())
}
fn hl_lv(g: &ParsedExportGraph, eid: u64, c: &mut Ch, d: usize) -> Result<(), String> {
    if d > MAX_D {
        return Err("lv depth".into());
    }
    let (s, a) = sp_any(g, eid)?;
    match (es_var(&s, "ExtLValue")?, a.as_slice()) {
        ("var", [n]) => {
            c.t(0);
            c.s(lean_str(g, *n)?);
        }
        ("index", [b, i]) => {
            c.t(1);
            hl_lv(g, *b, c, d + 1)?;
            hl_expr(g, *i, c, 0)?;
        }
        ("field", [b, f]) => {
            c.t(2);
            hl_lv(g, *b, c, d + 1)?;
            c.s(lean_str(g, *f)?);
        }
        _ => return Err("ExtLValue".into()),
    }
    Ok(())
}
fn hl_stmt(g: &ParsedExportGraph, eid: u64, c: &mut Ch, d: usize) -> Result<(), String> {
    if d > MAX_D {
        return Err("stmt depth".into());
    }
    let (s, a) = sp_any(g, eid)?;
    match (es_var(&s, "ExtStmt")?, a.as_slice()) {
        ("req" | "ens" | "replyOk", [e]) => {
            c.t(match s[4].as_str() {
                "req" => 0,
                "ens" => 1,
                _ => 9,
            });
            hl_expr(g, *e, c, 0)?;
        }
        ("letBind", [n, v]) => {
            c.t(2);
            c.s(lean_str(g, *n)?);
            hl_expr(g, *v, c, 0)?;
        }
        ("pick", [v, l, h, p, t]) => {
            c.t(3);
            c.s(lean_str(g, *v)?);
            hl_expr(g, *l, c, 0)?;
            hl_expr(g, *h, c, 0)?;
            hl_expr(g, *p, c, 0)?;
            c.u(lean_tie(g, *t)?);
        }
        ("nextAssign", [lv, v]) => {
            c.t(4);
            hl_lv(g, *lv, c, 0)?;
            hl_expr(g, *v, c, 0)?;
        }
        ("emitEff", [n, tg, xs]) => {
            c.t(5);
            c.s(lean_str(g, *n)?);
            c.u(lean_nat(g, *tg)?);
            hl_list(g, *xs, c, |x, c| hl_expr(g, x, c, 0))?;
        }
        ("declassify", [e, w, t]) => {
            c.t(6);
            hl_expr(g, *e, c, 0)?;
            let ow = lean_opt(g, *w)?;
            c.b(ow.is_some());
            if let Some(x) = ow {
                hl_expr(g, x, c, 0)?;
            }
            let ot = lean_opt(g, *t)?;
            c.b(ot.is_some());
            if let Some(x) = ot {
                c.s(lean_str(g, x)?);
            }
        }
        ("persistBarrier", []) => c.t(7),
        ("replyReject", []) => c.t(10),
        ("ifElse", [cd, th, el]) => {
            c.t(8);
            hl_expr(g, *cd, c, 0)?;
            for x in [th, el] {
                hl_list(g, *x, c, |y, c| hl_stmt(g, y, c, d + 1))?;
            }
        }
        _ => return Err("ExtStmt".into()),
    }
    Ok(())
}
fn hl_vd(g: &ParsedExportGraph, eid: u64, c: &mut Ch) -> Result<(), String> {
    let a = sp_eq(g, eid, &format!("{EPFX}ExtVarDecl.mk"), 2)?;
    c.s(lean_str(g, a[0])?);
    hl_ty(g, a[1], c, 0)
}
fn hl_vds(g: &ParsedExportGraph, eid: u64, c: &mut Ch) -> Result<(), String> {
    hl_list(g, eid, c, |x, c| hl_vd(g, x, c))
}
fn hl_ex_list(g: &ParsedExportGraph, eid: u64, c: &mut Ch, sub: bool) -> Result<(), String> {
    hl_list(g, eid, c, |x, c| {
        if sub {
            let mut h0 = Ch::new("ex");
            hl_expr(g, x, &mut h0, 0)?;
            c.d(h0.fin());
            Ok(())
        } else {
            hl_expr(g, x, c, 0)
        }
    })
}
fn hl_hdr_rest(
    g: &ParsedExportGraph,
    ps: u64,
    ss: u64,
    es: u64,
    ds: u64,
    vs: u64,
    c: &mut Ch,
) -> Result<(), String> {
    hl_list(g, ps, c, |x, c| {
        let a = sp_eq(g, x, &format!("{EPFX}ExtParamDecl.mk"), 3)?;
        let mut h0 = Ch::new("pa");
        h0.s(lean_str(g, a[0])?);
        hl_ty(g, a[1], &mut h0, 0)?;
        hl_expr(g, a[2], &mut h0, 0)?;
        c.d(h0.fin());
        Ok(())
    })?;
    hl_list(g, ss, c, |x, c| {
        let a = sp_eq(g, x, &format!("{EPFX}ExtStructDecl.mk"), 3)?;
        let mut h0 = Ch::new("st");
        h0.s(lean_str(g, a[0])?);
        h0.b(lean_bool(g, a[1])?);
        hl_list(g, a[2], &mut h0, |f, c| {
            let (k, v) = lean_prod(g, f)?;
            c.s(lean_str(g, k)?);
            hl_ty(g, v, c, 0)
        })?;
        c.d(h0.fin());
        Ok(())
    })?;
    hl_list(g, es, c, |x, c| {
        let a = sp_eq(g, x, &format!("{EPFX}ExtEnumDecl.mk"), 2)?;
        let mut h0 = Ch::new("en");
        h0.s(lean_str(g, a[0])?);
        hl_list(g, a[1], &mut h0, |v, c| {
            let (vn, pts) = lean_prod(g, v)?;
            c.s(lean_str(g, vn)?);
            hl_list(g, pts, c, |t, c| hl_ty(g, t, c, 0))
        })?;
        c.d(h0.fin());
        Ok(())
    })?;
    hl_list(g, ds, c, |x, c| {
        let a = sp_eq(g, x, &format!("{EPFX}ExtDefDecl.mk"), 4)?;
        let mut h0 = Ch::new("df");
        h0.s(lean_str(g, a[0])?);
        hl_list(g, a[1], &mut h0, |p, c| {
            let (pn, pt) = lean_prod(g, p)?;
            c.s(lean_str(g, pn)?);
            hl_ty(g, pt, c, 0)
        })?;
        hl_ty(g, a[2], &mut h0, 0)?;
        hl_expr(g, a[3], &mut h0, 0)?;
        c.d(h0.fin());
        Ok(())
    })?;
    hl_strs(g, vs, c)
}
fn hl_sts(g: &ParsedExportGraph, eid: u64, c: &mut Ch) -> Result<(), String> {
    let mut sc = Ch::new("st_blk");
    hl_list(g, eid, &mut sc, |x, sc| {
        let a = sp_eq(g, x, &format!("{EPFX}ExtStateDecl.mk"), 4)?;
        sc.s(lean_str(g, a[0])?);
        sc.b(
            if expr_is_const(g, a[1], &format!("{EPFX}ExtDurability.durable")) {
                true
            } else if expr_is_const(g, a[1], &format!("{EPFX}ExtDurability.ephemeral")) {
                false
            } else {
                return Err("ExtDurability".into());
            },
        );
        hl_ty(g, a[2], sc, 0)?;
        let oi = lean_opt(g, a[3])?;
        sc.b(oi.is_some());
        if let Some(i) = oi {
            hl_expr(g, i, sc, 0)?;
        }
        Ok(())
    })?;
    c.d(sc.fin());
    Ok(())
}
fn hl_effs(g: &ParsedExportGraph, eid: u64, c: &mut Ch) -> Result<(), String> {
    hl_list(g, eid, c, |x, c| {
        let a = sp_eq(g, x, &format!("{EPFX}ExtEffectDecl.mk"), 3)?;
        let mut h0 = Ch::new("ef");
        h0.s(lean_str(g, a[0])?);
        h0.u(lean_nat(g, a[1])?);
        hl_vds(g, a[2], &mut h0)?;
        c.d(h0.fin());
        Ok(())
    })
}
fn hl_hnds(g: &ParsedExportGraph, eid: u64, c: &mut Ch) -> Result<(), String> {
    let mut hc = Ch::new("hnds");
    hl_list(g, eid, &mut hc, |x, hc| {
        let a = sp_eq(g, x, &format!("{EPFX}ExtHandlerDef.mk"), 5)?;
        hc.s(lean_str(g, a[0])?);
        hc.u(lean_nat(g, a[1])?);
        hl_vds(g, a[2], hc)?;
        hl_ty(g, a[3], hc, 0)?;
        hl_list(g, a[4], hc, |s, hc| hl_stmt(g, s, hc, 0))
    })?;
    c.d(hc.fin());
    Ok(())
}
fn hl_hypers(g: &ParsedExportGraph, eid: u64, c: &mut Ch) -> Result<(), String> {
    hl_list(g, eid, c, |x, c| {
        let a = sp_eq(g, x, &format!("{EPFX}ExtHyperClause.mk"), 3)?;
        c.s(lean_str(g, a[0])?);
        c.s(lean_str(g, a[1])?);
        let mut h0 = Ch::new("hb");
        hl_expr(g, a[2], &mut h0, 0)?;
        c.d(h0.fin());
        Ok(())
    })
}
fn hl_ents(g: &ParsedExportGraph, eid: u64, c: &mut Ch) -> Result<(), String> {
    hl_list(g, eid, c, |x, c| {
        let (n, k) = lean_prod(g, x)?;
        c.s(lean_str(g, n)?);
        c.u(lean_nat(g, k)?);
        Ok(())
    })
}
fn hl_mach(g: &ParsedExportGraph, eid: u64, c: &mut Ch) -> Result<(), String> {
    let a = sp_eq(g, eid, &format!("{EPFX}ExtMachineSpec.mk"), 14)?;
    c.s(lean_str(g, a[0])?);
    hl_hdr_rest(g, a[1], a[2], a[3], a[4], a[5], c)?;
    hl_sts(g, a[6], c)?;
    hl_effs(g, a[7], c)?;
    hl_list(g, a[8], c, |x, c| {
        let ea = sp_eq(g, x, &format!("{EPFX}ExtExternPort.mk"), 4)?;
        let mut h0 = Ch::new("ep");
        h0.s(lean_str(g, ea[0])?);
        hl_strs(g, ea[1], &mut h0)?;
        hl_strs(g, ea[2], &mut h0)?;
        hl_ex_list(g, ea[3], &mut h0, false)?;
        c.d(h0.fin());
        Ok(())
    })?;
    hl_ents(g, a[9], c)?;
    hl_ex_list(g, a[10], c, true)?;
    hl_list(g, a[11], c, |x, c| {
        let ra = sp_eq(g, x, &format!("{EPFX}ExtRecoverClause.mk"), 2)?;
        c.u(lean_nat(g, ra[0])?);
        let ov = lean_opt(g, ra[1])?;
        c.b(ov.is_some());
        if let Some(v) = ov {
            c.s(lean_str(g, v)?);
        }
        Ok(())
    })?;
    hl_hypers(g, a[12], c)?;
    hl_hnds(g, a[13], c)
}
fn is_n_lams_none(g: &ParsedExportGraph, mut eid: u64, n: usize) -> bool {
    for _ in 0..n {
        let Some(u) = unwrap_mdata(g, eid) else {
            return false;
        };
        match g.exprs.get(&u).map(|x| &x.kind) {
            Some(ExprKind::Lam(_, b)) => eid = *b,
            _ => return false,
        }
    }
    lean_opt(g, eid).ok().is_some_and(|o| o.is_none())
}
fn lean_hooks_mask(g: &ParsedExportGraph, eid: u64) -> Result<u8, String> {
    if expr_is_const(g, eid, &format!("{EPFX}DomainHooks.none")) {
        return Ok(0);
    }
    if expr_is_const(
        g,
        eid,
        "WrelaTargets.Domains.PhysicsBridge.physicsDomainHooks",
    ) {
        return Ok(1);
    }
    if expr_is_const(g, eid, "WrelaTargets.Domains.PopulationCrn.crnDomainHooks") {
        return Ok(2);
    }
    let (s, a) = sp_any(g, eid)?;
    if seg_eq(&s, &format!("{EPFX}DomainHooks.mk"))
        && a.len() == 2
        && is_n_lams_none(g, a[0], 4)
        && is_n_lams_none(g, a[1], 3)
    {
        return Ok(0);
    }
    if seg_eq(&s, &format!("{EPFX}DomainHooks.compose"))
        && a.len() == 2
        && expr_is_const(
            g,
            a[0],
            "WrelaTargets.Domains.PhysicsBridge.physicsDomainHooks",
        )
        && expr_is_const(g, a[1], "WrelaTargets.Domains.PopulationCrn.crnDomainHooks")
    {
        return Ok(3);
    }
    Err(format!("unexpected DomainHooks term '{}'", s.join(".")))
}
pub fn verify_v3_challenge_spec(
    g: &ParsedExportGraph,
    spec_eid: u64,
    dep_eid: Option<u64>,
    hooks_eid: u64,
    vs: &VerifiedSpec,
) -> Result<(), String> {
    let (exp_s, exp_d, exp_hk) = hash_v3_spec(vs)?;
    let (s, a) = sp_any(g, spec_eid)?;
    let mut sc = Ch::new("ext");
    match (es_var(&s, "ExtSpec")?, a.as_slice()) {
        ("pure", [x]) => {
            sc.t(0);
            let p = sp_eq(g, *x, &format!("{EPFX}ExtPureSpec.mk"), 13)?;
            sc.s(lean_str(g, p[0])?);
            hl_hdr_rest(g, p[1], p[2], p[3], p[4], p[5], &mut sc)?;
            hl_vds(g, p[6], &mut sc)?;
            hl_vds(g, p[7], &mut sc)?;
            hl_ents(g, p[8], &mut sc)?;
            hl_ex_list(g, p[9], &mut sc, false)?;
            hl_ex_list(g, p[10], &mut sc, false)?;
            sc.u(lean_tie(g, p[11])?);
            hl_hypers(g, p[12], &mut sc)?;
        }
        ("machine", [x]) => {
            sc.t(1);
            hl_mach(g, *x, &mut sc)?;
        }
        ("stream", [x]) => {
            sc.t(2);
            let p = sp_eq(g, *x, &format!("{EPFX}ExtStreamSpec.mk"), 16)?;
            sc.s(lean_str(g, p[0])?);
            hl_hdr_rest(g, p[1], p[2], p[3], p[4], p[5], &mut sc)?;
            hl_sts(g, p[6], &mut sc)?;
            hl_vds(g, p[7], &mut sc)?;
            hl_vds(g, p[8], &mut sc)?;
            hl_ents(g, p[9], &mut sc)?;
            hl_ex_list(g, p[10], &mut sc, true)?;
            hl_list(g, p[11], &mut sc, |y, c| hl_stmt(g, y, c, 0))?;
            hl_ex_list(g, p[12], &mut sc, false)?;
            hl_ex_list(g, p[13], &mut sc, false)?;
            hl_hypers(g, p[14], &mut sc)?;
            sc.b(lean_bool(g, p[15])?);
        }
        ("relate", [x]) => {
            sc.t(3);
            let p = sp_eq(g, *x, &format!("{EPFX}ExtRelateSpec.mk"), 11)?;
            sc.s(lean_str(g, p[0])?);
            hl_hdr_rest(g, p[1], p[2], p[3], p[4], p[5], &mut sc)?;
            hl_vd(g, p[6], &mut sc)?;
            hl_vd(g, p[7], &mut sc)?;
            hl_ex_list(g, p[8], &mut sc, false)?;
            hl_ex_list(g, p[9], &mut sc, false)?;
            hl_list(g, p[10], &mut sc, |y, c| {
                let ra = sp_eq(g, y, &format!("{EPFX}ExtRoundtrip.mk"), 2)?;
                c.s(lean_str(g, ra[0])?);
                hl_expr(g, ra[1], c, 0)
            })?;
        }
        ("protocol", [x]) => {
            sc.t(4);
            let p = sp_eq(g, *x, &format!("{EPFX}ExtProtocolSpec.mk"), 11)?;
            sc.s(lean_str(g, p[0])?);
            hl_hdr_rest(g, p[1], p[2], p[3], p[4], p[5], &mut sc)?;
            hl_strs(g, p[6], &mut sc)?;
            hl_sts(g, p[7], &mut sc)?;
            hl_effs(g, p[8], &mut sc)?;
            hl_ex_list(g, p[9], &mut sc, true)?;
            hl_hnds(g, p[10], &mut sc)?;
        }
        ("compose", [x]) => {
            sc.t(5);
            let p = sp_eq(g, *x, &format!("{EPFX}ExtComposeSpec.mk"), 15)?;
            sc.s(lean_str(g, p[0])?);
            sc.b(lean_bool(g, p[1])?);
            hl_hdr_rest(g, p[2], p[3], p[4], p[5], p[6], &mut sc)?;
            hl_list(g, p[7], &mut sc, |y, c| {
                let (al, m) = lean_prod(g, y)?;
                c.s(lean_str(g, al)?);
                let mut mc = Ch::new("ch_m");
                hl_mach(g, m, &mut mc)?;
                c.d(mc.fin());
                Ok(())
            })?;
            hl_list(g, p[8], &mut sc, |y, c| {
                let (al, mn) = lean_prod(g, y)?;
                c.s(lean_str(g, al)?);
                c.s(lean_str(g, mn)?);
                Ok(())
            })?;
            hl_list(g, p[9], &mut sc, |y, c| {
                let ra = sp_eq(g, y, &format!("{EPFX}ExtRouteEdge.mk"), 5)?;
                for &k in &ra[..4] {
                    c.s(lean_str(g, k)?);
                }
                hl_list(g, ra[4], c, |m, c| {
                    c.u(lean_nat(g, m)?);
                    Ok(())
                })
            })?;
            hl_list(g, p[10], &mut sc, |y, c| {
                let ea = sp_eq(g, y, &format!("{EPFX}ExtExposedHandler.mk"), 6)?;
                c.s(lean_str(g, ea[0])?);
                c.u(lean_nat(g, ea[1])?);
                hl_vds(g, ea[2], c)?;
                c.s(lean_str(g, ea[3])?);
                c.s(lean_str(g, ea[4])?);
                hl_ex_list(g, ea[5], c, false)
            })?;
            hl_list(g, p[11], &mut sc, |y, c| {
                let (a0, rest) = lean_prod(g, y)?;
                let (a1, a2) = lean_prod(g, rest)?;
                c.s(lean_str(g, a0)?);
                c.s(lean_str(g, a1)?);
                c.s(lean_str(g, a2)?);
                Ok(())
            })?;
            hl_ex_list(g, p[12], &mut sc, true)?;
            hl_ex_list(g, p[13], &mut sc, false)?;
            sc.u(lean_nat(g, p[14])?);
        }
        ("crn", [x]) => {
            sc.t(6);
            let p = sp_eq(g, *x, &format!("{EPFX}ExtCrnSpec.mk"), 12)?;
            sc.s(lean_str(g, p[0])?);
            hl_hdr_rest(g, p[1], p[2], p[3], p[4], p[5], &mut sc)?;
            hl_ents(g, p[6], &mut sc)?;
            hl_list(g, p[7], &mut sc, |y, c| {
                let ra = sp_eq(g, y, &format!("{EPFX}ExtCrnRule.mk"), 4)?;
                hl_strs(g, ra[0], c)?;
                hl_strs(g, ra[1], c)?;
                c.i(lean_i64(g, ra[2])?);
                c.u(lean_nat(g, ra[3])?);
                Ok(())
            })?;
            hl_sts(g, p[8], &mut sc)?;
            hl_ex_list(g, p[9], &mut sc, true)?;
            hl_ex_list(g, p[10], &mut sc, false)?;
            hl_hnds(g, p[11], &mut sc)?;
        }
        (v, _) => return Err(format!("bad ExtSpec.{v}")),
    }
    if sc.fin() != exp_s {
        return Err(
            "Challenge.lean ExtSpec does not match verified --spec / --behavior-tlv".into(),
        );
    }
    if lean_hooks_mask(g, hooks_eid)? != exp_hk {
        return Err("Challenge.lean DomainHooks does not match verified --spec".into());
    }
    if let Some(de) = dep_eid {
        let da = sp_eq(g, de, &format!("{EPFX}DeployBudgetExtSpec.mk"), 8)?;
        let mut dc = Ch::new("dep");
        dc.b5(lean_bud5(g, da[0])?);
        dc.u(lean_nat(g, da[1])?);
        for k in [2, 3, 4] {
            dc.ob5(lean_opt(g, da[k])?.map(|v| lean_bud5(g, v)).transpose()?);
        }
        for k in [5, 6] {
            dc.ou(lean_opt(g, da[k])?.map(|v| lean_nat(g, v)).transpose()?);
        }
        dc.ob5(lean_opt(g, da[7])?.map(|v| lean_bud5(g, v)).transpose()?);
        if dc.fin() != exp_d {
            return Err(
                "Challenge.lean DeployBudgetExtSpec does not match verified --spec / --deploy-tlv"
                    .into(),
            );
        }
    }
    Ok(())
}

// 4. Canonical v4 Lean Kernel Export Decoders (`WrelaCore.Core.CanonicalV4.*`)

const V4PFX: &str = "WrelaCore.Core.CanonicalV4.";

fn v4_var<'a>(segs: &'a [String], ty_name: &str) -> Result<&'a str, String> {
    if segs.len() == 5
        && segs[0] == "WrelaCore"
        && segs[1] == "Core"
        && segs[2] == "CanonicalV4"
        && segs[3] == ty_name
    {
        Ok(segs[4].as_str())
    } else {
        Err(format!(
            "expected {V4PFX}{ty_name}.*, got '{}'",
            segs.join(".")
        ))
    }
}

fn lean_u32_bitvec(g: &ParsedExportGraph, eid: u64) -> Result<u32, String> {
    let (s, a) = sp_any(g, eid)?;
    let n = if seg_eq(&s, "BitVec.ofNat") && a.len() == 2 && lean_nat(g, a[0])? == 32 {
        lean_nat(g, a[1])?
    } else if seg_eq(&s, "OfNat.ofNat") && a.len() == 3 {
        let bv = sp_eq(g, a[0], "BitVec", 1)?;
        if lean_nat(g, bv[0])? != 32 {
            return Err("non-32 BitVec".into());
        }
        let v = lean_nat(g, a[1])?;
        let ia = sp_eq(g, a[2], "BitVec.instOfNat", 2)?;
        if lean_nat(g, ia[0])? != 32 || lean_nat(g, ia[1])? != v {
            return Err("BitVec.instOfNat 32 mismatch".into());
        }
        v
    } else {
        return Err(format!("invalid BitVec 32 term '{}'", s.join(".")));
    };
    u32::try_from(n).map_err(|_| "BitVec 32 value overflow".into())
}

pub fn lean_words_list(g: &ParsedExportGraph, eid: u64) -> Result<Vec<u32>, String> {
    lean_list(g, eid)?
        .into_iter()
        .map(|x| lean_u32_bitvec(g, x))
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

fn lean_v4_binop(
    g: &ParsedExportGraph,
    eid: u64,
) -> Result<wrela_admit::canon_v4_roundtrip::CanonV4BinOp, String> {
    use wrela_admit::canon_v4_roundtrip::CanonV4BinOp;
    let (s, a) = sp_any(g, eid)?;
    if !a.is_empty() {
        return Err("CanonV4BinOp takes 0 args".into());
    }
    Ok(match v4_var(&s, "CanonV4BinOp")? {
        "iff" => CanonV4BinOp::Iff,
        "imp" => CanonV4BinOp::Imp,
        "or" => CanonV4BinOp::Or,
        "and" => CanonV4BinOp::And,
        "eq" => CanonV4BinOp::Eq,
        "ne" => CanonV4BinOp::Ne,
        "lt" => CanonV4BinOp::Lt,
        "le" => CanonV4BinOp::Le,
        "gt" => CanonV4BinOp::Gt,
        "ge" => CanonV4BinOp::Ge,
        "bitOr" => CanonV4BinOp::BitOr,
        "bitXor" => CanonV4BinOp::BitXor,
        "bitAnd" => CanonV4BinOp::BitAnd,
        "shl" => CanonV4BinOp::Shl,
        "shr" => CanonV4BinOp::Shr,
        "add" => CanonV4BinOp::Add,
        "sub" => CanonV4BinOp::Sub,
        "mul" => CanonV4BinOp::Mul,
        "div" => CanonV4BinOp::Div,
        "mod" => CanonV4BinOp::Mod,
        other => return Err(format!("unknown CanonV4BinOp.{other}")),
    })
}

fn lean_v4_unop(
    g: &ParsedExportGraph,
    eid: u64,
) -> Result<wrela_admit::canon_v4_roundtrip::CanonV4UnOp, String> {
    use wrela_admit::canon_v4_roundtrip::CanonV4UnOp;
    let (s, a) = sp_any(g, eid)?;
    if !a.is_empty() {
        return Err("CanonV4UnOp takes 0 args".into());
    }
    Ok(match v4_var(&s, "CanonV4UnOp")? {
        "not" => CanonV4UnOp::Not,
        "neg" => CanonV4UnOp::Neg,
        "bitNot" => CanonV4UnOp::BitNot,
        other => return Err(format!("unknown CanonV4UnOp.{other}")),
    })
}

fn lean_v4_quant(
    g: &ParsedExportGraph,
    eid: u64,
) -> Result<wrela_admit::canon_v4_roundtrip::CanonV4QuantKind, String> {
    use wrela_admit::canon_v4_roundtrip::CanonV4QuantKind;
    let (s, a) = sp_any(g, eid)?;
    if !a.is_empty() {
        return Err("CanonV4QuantKind takes 0 args".into());
    }
    Ok(match v4_var(&s, "CanonV4QuantKind")? {
        "forallQ" => CanonV4QuantKind::Forall,
        "existsQ" => CanonV4QuantKind::Exists,
        "sumQ" => CanonV4QuantKind::Sum,
        "countQ" => CanonV4QuantKind::Count,
        other => return Err(format!("unknown CanonV4QuantKind.{other}")),
    })
}

fn lean_v4_tie(
    g: &ParsedExportGraph,
    eid: u64,
) -> Result<wrela_admit::canon_v4_roundtrip::CanonV4TiePolicy, String> {
    use wrela_admit::canon_v4_roundtrip::CanonV4TiePolicy;
    let (s, a) = sp_any(g, eid)?;
    if !a.is_empty() {
        return Err("CanonV4TiePolicy takes 0 args".into());
    }
    Ok(match v4_var(&s, "CanonV4TiePolicy")? {
        "any" => CanonV4TiePolicy::Any,
        "smallest" => CanonV4TiePolicy::Smallest,
        "largest" => CanonV4TiePolicy::Largest,
        "lexicographic" => CanonV4TiePolicy::Lexicographic,
        "unique" => CanonV4TiePolicy::Unique,
        other => return Err(format!("unknown CanonV4TiePolicy.{other}")),
    })
}

fn lean_v4_durability(
    g: &ParsedExportGraph,
    eid: u64,
) -> Result<wrela_admit::canon_v4_roundtrip::CanonV4Durability, String> {
    use wrela_admit::canon_v4_roundtrip::CanonV4Durability;
    let (s, a) = sp_any(g, eid)?;
    if !a.is_empty() {
        return Err("CanonV4Durability takes 0 args".into());
    }
    Ok(match v4_var(&s, "CanonV4Durability")? {
        "durable" => CanonV4Durability::Durable,
        "ephemeral" => CanonV4Durability::Ephemeral,
        "secret" => CanonV4Durability::Secret,
        other => return Err(format!("unknown CanonV4Durability.{other}")),
    })
}

fn lean_v4_mem_mode(
    g: &ParsedExportGraph,
    eid: u64,
) -> Result<wrela_admit::canon_v4_roundtrip::CanonV4MemoryMode, String> {
    use wrela_admit::canon_v4_roundtrip::CanonV4MemoryMode;
    let (s, a) = sp_any(g, eid)?;
    if !a.is_empty() {
        return Err("CanonV4MemoryMode takes 0 args".into());
    }
    Ok(match v4_var(&s, "CanonV4MemoryMode")? {
        "privateV1" => CanonV4MemoryMode::PrivateV1,
        "sharedRegionsV1" => CanonV4MemoryMode::SharedRegionsV1,
        other => return Err(format!("unknown CanonV4MemoryMode.{other}")),
    })
}

fn lean_v4_type(
    g: &ParsedExportGraph,
    eid: u64,
    depth: usize,
) -> Result<wrela_admit::canon_v4_roundtrip::CanonV4Type, String> {
    use wrela_admit::canon_v4_roundtrip::CanonV4Type;
    if depth > wrela_admit::canon_v4_roundtrip::CANON_V4_MAX_DEPTH {
        return Err("CanonV4Type depth > 64".into());
    }
    let (s, a) = sp_any(g, eid)?;
    Ok(match (v4_var(&s, "CanonV4Type")?, a.as_slice()) {
        ("unit", []) => CanonV4Type::Unit,
        ("bool", []) => CanonV4Type::Bool,
        ("u8", []) => CanonV4Type::U8,
        ("u64", []) => CanonV4Type::U64,
        ("i64", []) => CanonV4Type::I64,
        ("int", []) => CanonV4Type::Int,
        ("rat", []) => CanonV4Type::Rat,
        ("bitVec", [w]) => CanonV4Type::BitVec(lean_nat(g, *w)?),
        ("seq", [el, mn, mx]) => CanonV4Type::Seq {
            elem: Box::new(lean_v4_type(g, *el, depth + 1)?),
            min_len: lean_nat(g, *mn)?,
            max_len: lean_nat(g, *mx)?,
        },
        ("map", [k, v, cap]) => CanonV4Type::Map {
            key: Box::new(lean_v4_type(g, *k, depth + 1)?),
            val: Box::new(lean_v4_type(g, *v, depth + 1)?),
            max_cap: lean_nat(g, *cap)?,
        },
        ("result", [ok, err]) => CanonV4Type::Result {
            ok: Box::new(lean_v4_type(g, *ok, depth + 1)?),
            err: Box::new(lean_v4_type(g, *err, depth + 1)?),
        },
        ("option", [inn]) => CanonV4Type::Option(Box::new(lean_v4_type(g, *inn, depth + 1)?)),
        ("named", [nm]) => CanonV4Type::Named(lean_str(g, *nm)?.into()),
        ("linear", [inn]) => CanonV4Type::Linear(Box::new(lean_v4_type(g, *inn, depth + 1)?)),
        ("secret", [inn]) => CanonV4Type::Secret(Box::new(lean_v4_type(g, *inn, depth + 1)?)),
        (v, _) => return Err(format!("bad CanonV4Type.{v}/{}", a.len())),
    })
}

fn lean_v4_expr(
    g: &ParsedExportGraph,
    eid: u64,
    depth: usize,
) -> Result<wrela_admit::canon_v4_roundtrip::CanonV4Expr, String> {
    use wrela_admit::canon_v4_roundtrip::CanonV4Expr;
    if depth > wrela_admit::canon_v4_roundtrip::CANON_V4_MAX_DEPTH {
        return Err("CanonV4Expr depth > 64".into());
    }
    let (s, a) = sp_any(g, eid)?;
    Ok(match (v4_var(&s, "CanonV4Expr")?, a.as_slice()) {
        ("unitLit", []) => CanonV4Expr::UnitLit,
        ("boolLit", [b]) => CanonV4Expr::BoolLit(lean_bool(g, *b)?),
        ("u64Lit", [v]) => CanonV4Expr::U64Lit(lean_nat(g, *v)?),
        ("i64Lit", [v]) => CanonV4Expr::I64Lit(lean_i64(g, *v)?),
        ("ratLit", [n, d]) => CanonV4Expr::RatLit {
            num: lean_i64(g, *n)?,
            den: lean_nat(g, *d)?,
        },
        ("strLit", [st]) => CanonV4Expr::StrLit(lean_str(g, *st)?.into()),
        ("var", [nm]) => CanonV4Expr::Var(lean_str(g, *nm)?.into()),
        ("old", [nm]) => CanonV4Expr::Old(lean_str(g, *nm)?.into()),
        ("next", [nm]) => CanonV4Expr::Next(lean_str(g, *nm)?.into()),
        ("field", [base, fnm]) => CanonV4Expr::Field {
            base: Box::new(lean_v4_expr(g, *base, depth + 1)?),
            field: lean_str(g, *fnm)?.into(),
        },
        ("index", [base, idx]) => CanonV4Expr::Index {
            base: Box::new(lean_v4_expr(g, *base, depth + 1)?),
            idx: Box::new(lean_v4_expr(g, *idx, depth + 1)?),
        },
        ("call", [fnm, args]) => CanonV4Expr::Call {
            func: lean_str(g, *fnm)?.into(),
            args: lean_list(g, *args)?
                .into_iter()
                .map(|x| lean_v4_expr(g, x, depth + 1))
                .collect::<Result<_, _>>()?,
        },
        ("unOp", [op, arg]) => CanonV4Expr::UnOp {
            op: lean_v4_unop(g, *op)?,
            arg: Box::new(lean_v4_expr(g, *arg, depth + 1)?),
        },
        ("binOp", [op, lhs, rhs]) => CanonV4Expr::BinOp {
            op: lean_v4_binop(g, *op)?,
            lhs: Box::new(lean_v4_expr(g, *lhs, depth + 1)?),
            rhs: Box::new(lean_v4_expr(g, *rhs, depth + 1)?),
        },
        ("letE", [nm, val, body]) => CanonV4Expr::Let {
            name: lean_str(g, *nm)?.into(),
            val: Box::new(lean_v4_expr(g, *val, depth + 1)?),
            body: Box::new(lean_v4_expr(g, *body, depth + 1)?),
        },
        ("ifE", [c, t, e]) => CanonV4Expr::If {
            cond: Box::new(lean_v4_expr(g, *c, depth + 1)?),
            then_e: Box::new(lean_v4_expr(g, *t, depth + 1)?),
            else_e: Box::new(lean_v4_expr(g, *e, depth + 1)?),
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
                    lean_v4_expr(g, body_e, depth + 1)?,
                ));
            }
            CanonV4Expr::Match {
                scrut: Box::new(lean_v4_expr(g, *sc, depth + 1)?),
                arms: decoded_arms,
            }
        }
        ("quant", [k, vnm, lo, hi, body]) => CanonV4Expr::Quant {
            kind: lean_v4_quant(g, *k)?,
            var: lean_str(g, *vnm)?.into(),
            lo: Box::new(lean_v4_expr(g, *lo, depth + 1)?),
            hi: Box::new(lean_v4_expr(g, *hi, depth + 1)?),
            body: Box::new(lean_v4_expr(g, *body, depth + 1)?),
        },
        (v, _) => return Err(format!("bad CanonV4Expr.{v}/{}", a.len())),
    })
}

fn lean_v4_param(
    g: &ParsedExportGraph,
    eid: u64,
) -> Result<wrela_admit::canon_v4_roundtrip::CanonV4Param, String> {
    let a = sp_eq(g, eid, &format!("{V4PFX}CanonV4Param.mk"), 2)?;
    Ok(wrela_admit::canon_v4_roundtrip::CanonV4Param {
        name: lean_str(g, a[0])?.into(),
        ty: lean_v4_type(g, a[1], 0)?,
    })
}

pub fn lean_v4_behavior(
    g: &ParsedExportGraph,
    eid: u64,
) -> Result<wrela_admit::canon_v4_roundtrip::CanonV4Behavior, String> {
    use wrela_admit::canon_v4_roundtrip::*;
    let (s, a) = sp_any(g, eid)?;
    match (v4_var(&s, "CanonV4Behavior")?, a.as_slice()) {
        ("pure", [x]) => {
            let p = sp_eq(g, *x, &format!("{V4PFX}CanonV4Pure.mk"), 7)?;
            Ok(CanonV4Behavior::Pure(CanonV4Pure {
                name: lean_str(g, p[0])?.into(),
                params: lean_list(g, p[1])?
                    .into_iter()
                    .map(|e| lean_v4_param(g, e))
                    .collect::<Result<_, _>>()?,
                ret_ty: lean_v4_type(g, p[2], 0)?,
                dom: lean_v4_expr(g, p[3], 0)?,
                accept: lean_v4_expr(g, p[4], 0)?,
                ensure: lean_v4_expr(g, p[5], 0)?,
                tie: lean_v4_tie(g, p[6])?,
            }))
        }
        ("transition", [x]) => {
            let t = sp_eq(g, *x, &format!("{V4PFX}CanonV4Transition.mk"), 6)?;
            let states = lean_list(g, t[1])?
                .into_iter()
                .map(|se| {
                    let sa = sp_eq(g, se, &format!("{V4PFX}CanonV4StateField.mk"), 4)?;
                    Ok(CanonV4StateField {
                        durability: lean_v4_durability(g, sa[0])?,
                        name: lean_str(g, sa[1])?.into(),
                        ty: lean_v4_type(g, sa[2], 0)?,
                        init: lean_v4_expr(g, sa[3], 0)?,
                    })
                })
                .collect::<Result<Vec<_>, String>>()?;
            let handlers = lean_list(g, t[2])?
                .into_iter()
                .map(|he| {
                    let ha = sp_eq(g, he, &format!("{V4PFX}CanonV4Handler.mk"), 9)?;
                    let emits = lean_list(g, ha[7])?
                        .into_iter()
                        .map(|ee| {
                            let ea = sp_eq(g, ee, &format!("{V4PFX}CanonV4EffectCall.mk"), 2)?;
                            Ok(CanonV4EffectCall {
                                name: lean_str(g, ea[0])?.into(),
                                args: lean_list(g, ea[1])?
                                    .into_iter()
                                    .map(|ae| lean_v4_expr(g, ae, 0))
                                    .collect::<Result<_, _>>()?,
                            })
                        })
                        .collect::<Result<Vec<_>, String>>()?;
                    Ok(CanonV4Handler {
                        name: lean_str(g, ha[0])?.into(),
                        params: lean_list(g, ha[1])?
                            .into_iter()
                            .map(|pe| lean_v4_param(g, pe))
                            .collect::<Result<_, _>>()?,
                        ok_ty: lean_v4_type(g, ha[2], 0)?,
                        err_ty: lean_v4_type(g, ha[3], 0)?,
                        dom: lean_v4_expr(g, ha[4], 0)?,
                        accept: lean_v4_expr(g, ha[5], 0)?,
                        changes: lean_list(g, ha[6])?
                            .into_iter()
                            .map(|ce| Ok(lean_str(g, ce)?.to_string()))
                            .collect::<Result<_, String>>()?,
                        emits,
                        ensure: lean_v4_expr(g, ha[8], 0)?,
                    })
                })
                .collect::<Result<Vec<_>, String>>()?;
            let invariants = lean_list(g, t[3])?
                .into_iter()
                .map(|ie| lean_v4_expr(g, ie, 0))
                .collect::<Result<Vec<_>, String>>()?;
            let conserves = lean_list(g, t[4])?
                .into_iter()
                .map(|ce| lean_v4_expr(g, ce, 0))
                .collect::<Result<Vec<_>, String>>()?;
            let releases = lean_list(g, t[5])?
                .into_iter()
                .map(|re| {
                    let ra = sp_eq(g, re, &format!("{V4PFX}CanonV4Release.mk"), 4)?;
                    Ok(CanonV4Release {
                        name: lean_str(g, ra[0])?.into(),
                        handler: lean_str(g, ra[1])?.into(),
                        when_e: lean_v4_expr(g, ra[2], 0)?,
                        reveal_e: lean_v4_expr(g, ra[3], 0)?,
                    })
                })
                .collect::<Result<Vec<_>, String>>()?;
            Ok(CanonV4Behavior::Transition(CanonV4Transition {
                name: lean_str(g, t[0])?.into(),
                states,
                handlers,
                invariants,
                conserves,
                releases,
            }))
        }
        ("birel", [x]) => {
            let b = sp_eq(g, *x, &format!("{V4PFX}CanonV4BiRel.mk"), 10)?;
            Ok(CanonV4Behavior::BiRel(CanonV4BiRel {
                name: lean_str(g, b[0])?.into(),
                a_name: lean_str(g, b[1])?.into(),
                a_ty: lean_v4_type(g, b[2], 0)?,
                b_name: lean_str(g, b[3])?.into(),
                b_ty: lean_v4_type(g, b[4], 0)?,
                dom_fwd: lean_v4_expr(g, b[5], 0)?,
                dom_inv: lean_v4_expr(g, b[6], 0)?,
                canon_a: lean_v4_expr(g, b[7], 0)?,
                canon_b: lean_v4_expr(g, b[8], 0)?,
                rel: lean_v4_expr(g, b[9], 0)?,
            }))
        }
        ("compose", [x]) => {
            let c = sp_eq(g, *x, &format!("{V4PFX}CanonV4Compose.mk"), 4)?;
            let children = lean_list(g, c[1])?
                .into_iter()
                .map(|che| {
                    let ca = sp_eq(g, che, &format!("{V4PFX}CanonV4Child.mk"), 2)?;
                    Ok(CanonV4Child {
                        alias: lean_str(g, ca[0])?.into(),
                        behavior_id_hex: lean_str(g, ca[1])?.into(),
                    })
                })
                .collect::<Result<Vec<_>, String>>()?;
            let routes = lean_list(g, c[2])?
                .into_iter()
                .map(|rte| {
                    let ra = sp_eq(g, rte, &format!("{V4PFX}CanonV4Route.mk"), 4)?;
                    Ok(CanonV4Route {
                        src_alias: lean_str(g, ra[0])?.into(),
                        src_eff: lean_str(g, ra[1])?.into(),
                        dst_alias: lean_str(g, ra[2])?.into(),
                        dst_cmd: lean_str(g, ra[3])?.into(),
                    })
                })
                .collect::<Result<Vec<_>, String>>()?;
            let invariants = lean_list(g, c[3])?
                .into_iter()
                .map(|ie| lean_v4_expr(g, ie, 0))
                .collect::<Result<Vec<_>, String>>()?;
            Ok(CanonV4Behavior::Compose(CanonV4Compose {
                name: lean_str(g, c[0])?.into(),
                children,
                routes,
                invariants,
            }))
        }
        (v, _) => Err(format!("bad CanonV4Behavior.{v}/{}", a.len())),
    }
}

pub fn lean_v4_deploy(
    g: &ParsedExportGraph,
    eid: u64,
) -> Result<wrela_admit::canon_v4_roundtrip::CanonV4Deploy, String> {
    use wrela_admit::canon_v4_roundtrip::{CanonV4Deploy, CanonV4StepBudget};
    let d = sp_eq(g, eid, &format!("{V4PFX}CanonV4Deploy.mk"), 7)?;
    let sb = sp_eq(g, d[2], &format!("{V4PFX}CanonV4StepBudget.mk"), 5)?;
    let extra_constraints = lean_list(g, d[6])?
        .into_iter()
        .map(|kv| {
            let (k, v) = lean_prod(g, kv)?;
            Ok((lean_str(g, k)?.to_string(), lean_str(g, v)?.to_string()))
        })
        .collect::<Result<Vec<_>, String>>()?;
    Ok(CanonV4Deploy {
        checker_version: lean_nat(g, d[0])?,
        target: lean_str(g, d[1])?.into(),
        step_budget: CanonV4StepBudget {
            lin_num: lean_nat(g, sb[0])?,
            lin_den: lean_nat(g, sb[1])?,
            log_mul: lean_nat(g, sb[2])?,
            quad_mul: lean_nat(g, sb[3])?,
            const_val: lean_nat(g, sb[4])?,
        },
        max_effects: lean_nat(g, d[3])?,
        max_mem_bytes: lean_nat(g, d[4])?,
        memory_mode: lean_v4_mem_mode(g, d[5])?,
        extra_constraints,
    })
}

pub fn lean_v4_nat(g: &ParsedExportGraph, eid: u64) -> Result<u64, String> {
    lean_nat(g, eid)
}

pub fn lean_v4_is_empty_list(g: &ParsedExportGraph, eid: u64) -> Result<bool, String> {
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
/// `List UInt8` cons-chain up to `CANON_V4_MAX_BYTES`.
pub fn lean_v4_bytes(g: &ParsedExportGraph, mut eid: u64) -> Result<Vec<u8>, String> {
    let (s, a) = sp_any(g, eid)?;
    if seg_eq(&s, "WrelaCore.Grammar.asciiBytes") && a.len() == 1 {
        let raw = lean_str(g, a[0])?;
        if !raw.is_ascii() {
            return Err("WrelaCore.Grammar.asciiBytes argument must be valid ASCII".into());
        }
        if raw.len() > wrela_admit::canon_v4_roundtrip::CANON_V4_MAX_BYTES {
            return Err("WrelaCore.Grammar.asciiBytes exceeds CANON_V4_MAX_BYTES".into());
        }
        return Ok(raw.as_bytes().to_vec());
    }
    if seg_eq(&s, "WrelaCore.Core.ElaborationWitness.hexBytes") && a.len() == 1 {
        let raw = lean_str(g, a[0])?;
        let bs = raw.as_bytes();
        if !bs.len().is_multiple_of(2)
            || bs.len() / 2 > wrela_admit::canon_v4_roundtrip::CANON_V4_MAX_BYTES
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
    let mut out = Vec::new();
    let max_b = wrela_admit::canon_v4_roundtrip::CANON_V4_MAX_BYTES;
    loop {
        let (ls, la) = sp_any(g, eid)?;
        if seg_eq(&ls, "List.nil") && la.len() == 1 {
            return Ok(out);
        } else if seg_eq(&ls, "List.cons") && la.len() == 3 {
            if out.len() >= max_b {
                return Err(format!("List UInt8 exceeds max {max_b} bytes"));
            }
            out.push(lean_u8(g, la[1])?);
            eid = la[2];
        } else {
            return Err(format!("expected List UInt8, got '{}'", ls.join(".")));
        }
    }
}

/// Decodes `List (String × List UInt8)` import pins directly from `Challenge.ndjson`.
pub fn lean_v4_import_pins(
    g: &ParsedExportGraph,
    eid: u64,
) -> Result<Vec<(String, Vec<u8>)>, String> {
    lean_list(g, eid)?
        .into_iter()
        .map(|entry| {
            let (pkg_e, bytes_e) = lean_prod(g, entry)?;
            let pkg = lean_str(g, pkg_e)?.to_string();
            let raw = lean_v4_bytes(g, bytes_e)?;
            Ok((pkg, raw))
        })
        .collect()
}
