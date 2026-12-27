import CoreF

/-!
# CoreFComb — Compositional `RCost` / `EvalEB` / `EvalTB` Combinators,
  Overflow-Safe Arithmetic Bridges, and Canonical `FVal` Codecs

Provides O(1) per-AST-node proof combinators over `CoreF.EvalE` / `EvalT` / `EvalArgs`
for use by generated `WrelaRoundtripBundle` proofs. The checker itself must still
supply a bounded evaluation derivation for every valid input.
-/

-- Proof library only: do not emit native recursion or constructor-index helpers.
noncomputable section

namespace CoreF

/-! ## Section 1: `RCost` Partial Order & Monotone Cost Combinators -/

def RCost.le (a b : RCost) : Prop :=
  a.steps ≤ b.steps ∧ a.netAlloc ≤ b.netAlloc ∧ a.peakHp ≤ b.peakHp ∧
  a.peakSp ≤ b.peakSp ∧ a.peakCsp ≤ b.peakCsp

theorem RCost.le_refl (a : RCost) : a.le a :=
  ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩

theorem RCost.le_trans {a b c : RCost} (h1 : a.le b) (h2 : b.le c) : a.le c :=
  ⟨Nat.le_trans h1.1 h2.1, Nat.le_trans h1.2.1 h2.2.1, Nat.le_trans h1.2.2.1 h2.2.2.1,
   Nat.le_trans h1.2.2.2.1 h2.2.2.2.1, Nat.le_trans h1.2.2.2.2 h2.2.2.2.2⟩

def RCost.cLit : RCost := ⟨1, 0, 0, 1, 0⟩
def RCost.cNil : RCost := ⟨0, 0, 0, 0, 0⟩

def RCost.unop (c : RCost) : RCost :=
  ⟨c.steps + 1, c.netAlloc, c.peakHp, max c.peakSp 1, c.peakCsp⟩

def RCost.binop (c1 c2 : RCost) : RCost :=
  ⟨c1.steps + c2.steps + 1, c1.netAlloc + c2.netAlloc,
   max c1.peakHp (c1.netAlloc + c2.peakHp),
   max c1.peakSp (max (1 + c2.peakSp) 2),
   max c1.peakCsp c2.peakCsp⟩

def RCost.ctorN (k : Nat) (c : RCost) : RCost :=
  ⟨c.steps + 1, c.netAlloc + k + 1,
   max c.peakHp (c.netAlloc + k + 1),
   max c.peakSp k, c.peakCsp⟩

def RCost.iteE (cc cb : RCost) : RCost :=
  ⟨cc.steps + 1 + cb.steps + 1, cc.netAlloc + cb.netAlloc,
   max cc.peakHp (cc.netAlloc + cb.peakHp),
   max (max cc.peakSp 1) cb.peakSp,
   max cc.peakCsp cb.peakCsp⟩

def RCost.callE (argc : Nat) (ca cb : RCost) : RCost :=
  ⟨ca.steps + 1 + cb.steps, ca.netAlloc + cb.netAlloc,
   max ca.peakHp (ca.netAlloc + cb.peakHp),
   max (max ca.peakSp argc) cb.peakSp,
   max ca.peakCsp (1 + cb.peakCsp)⟩

def RCost.mkCloE (k : Nat) (cc : RCost) : RCost :=
  ⟨1 + cc.steps + 1, cc.netAlloc + k + 2,
   max cc.peakHp (cc.netAlloc + k + 2),
   max 1 (max (1 + cc.peakSp) (1 + k)), cc.peakCsp⟩

def RCost.applyE (capCnt argc : Nat) (cf ca cb : RCost) : RCost :=
  ⟨cf.steps + ca.steps + 1 + cb.steps, cf.netAlloc + ca.netAlloc + cb.netAlloc,
   max cf.peakHp (max (cf.netAlloc + ca.peakHp) (cf.netAlloc + ca.netAlloc + cb.peakHp)),
   max cf.peakSp (max (1 + ca.peakSp) (max (1 + argc) (max (capCnt + argc) cb.peakSp))),
   max cf.peakCsp (max ca.peakCsp (1 + cb.peakCsp))⟩

def RCost.arenaWordE (cb : RCost) : RCost :=
  ⟨1 + cb.steps + 1, 0, cb.peakHp, max 2 (1 + cb.peakSp), cb.peakCsp⟩

def RCost.arenaDigestE (cb : RCost) : RCost :=
  ⟨1 + cb.steps + 1, 9, max cb.peakHp 9, max 2 (1 + cb.peakSp), cb.peakCsp⟩

def RCost.retT (flen : Nat) (ce : RCost) : RCost :=
  ⟨ce.steps + 1, ce.netAlloc, ce.peakHp, max 1 (flen + ce.peakSp), ce.peakCsp⟩

def RCost.letT (flen : Nat) (c1 c2 : RCost) : RCost :=
  ⟨c1.steps + c2.steps, c1.netAlloc + c2.netAlloc,
   max c1.peakHp (c1.netAlloc + c2.peakHp),
   max (flen + c1.peakSp) c2.peakSp, max c1.peakCsp c2.peakCsp⟩

def RCost.iteT (flen : Nat) (cc cb : RCost) : RCost :=
  ⟨cc.steps + 1 + cb.steps, cc.netAlloc + cb.netAlloc,
   max cc.peakHp (cc.netAlloc + cb.peakHp),
   max (flen + max cc.peakSp 1) cb.peakSp, max cc.peakCsp cb.peakCsp⟩

def RCost.tailCallT (flen argc : Nat) (ca cb : RCost) : RCost :=
  ⟨ca.steps + 1 + cb.steps, ca.netAlloc + cb.netAlloc,
   max ca.peakHp (ca.netAlloc + cb.peakHp),
   max (flen + max ca.peakSp argc) cb.peakSp, max ca.peakCsp cb.peakCsp⟩

def RCost.consA (c1 c2 : RCost) : RCost :=
  ⟨c1.steps + c2.steps, c1.netAlloc + c2.netAlloc,
   max c1.peakHp (c1.netAlloc + c2.peakHp),
   max c1.peakSp (1 + c2.peakSp), max c1.peakCsp c2.peakCsp⟩

def RCost.lub (a b : RCost) : RCost :=
  ⟨max a.steps b.steps, max a.netAlloc b.netAlloc, max a.peakHp b.peakHp,
   max a.peakSp b.peakSp, max a.peakCsp b.peakCsp⟩

theorem RCost.le_lub_left (a b : RCost) : a.le (a.lub b) :=
  ⟨Nat.le_max_left _ _, Nat.le_max_left _ _, Nat.le_max_left _ _,
   Nat.le_max_left _ _, Nat.le_max_left _ _⟩

theorem RCost.le_lub_right (a b : RCost) : b.le (a.lub b) :=
  ⟨Nat.le_max_right _ _, Nat.le_max_right _ _, Nat.le_max_right _ _,
   Nat.le_max_right _ _, Nat.le_max_right _ _⟩

end CoreF

namespace CoreFComb

open WrelaCore.Isa.Rv64
open WrelaCore.Constitution
open WrelaCore.Grammar
open MiniImpCompiler
open CoreFVM
open CoreF

/-! ## Section 2: `EvalEB`, `EvalTB`, `EvalArgsB` & O(1) Proof Combinators -/

def EvalEB (wire : List UInt8) (prog : FProg) (frame : List (Option FVal))
    (e : FExpr) (v : FVal) (b : RCost) : Prop :=
  ∃ c : RCost, EvalE wire prog frame e v c ∧ c.le b

def EvalTB (wire : List UInt8) (prog : FProg) (frame : List (Option FVal))
    (e : FExpr) (v : FVal) (b : RCost) : Prop :=
  ∃ c : RCost, EvalT wire prog frame e v c ∧ c.le b

def EvalArgsB (wire : List UInt8) (prog : FProg) (frame : List (Option FVal))
    (es : List FExpr) (vs : List FVal) (b : RCost) : Prop :=
  ∃ c : RCost, EvalArgs wire prog frame es vs c ∧ c.le b

theorem EvalTB.to_EvalTLe {wire prog frame e v b} (h : EvalTB wire prog frame e v b) :
    EvalTLe wire prog frame e v b.steps b.netAlloc b.peakHp b.peakSp b.peakCsp := by
  rcases h with ⟨c, he, h1, h2, h3, h4, h5⟩
  exact ⟨c, he, h1, h2, h3, h4, h5⟩

theorem EvalEB.mono {wire prog frame e v b1 b2}
    (h : EvalEB wire prog frame e v b1) (hle : b1.le b2) :
    EvalEB wire prog frame e v b2 := by
  rcases h with ⟨c, he, hc⟩; exact ⟨c, he, RCost.le_trans hc hle⟩

theorem EvalTB.mono {wire prog frame e v b1 b2}
    (h : EvalTB wire prog frame e v b1) (hle : b1.le b2) :
    EvalTB wire prog frame e v b2 := by
  rcases h with ⟨c, he, hc⟩; exact ⟨c, he, RCost.le_trans hc hle⟩

theorem EvalArgsB.mono {wire prog frame es vs b1 b2}
    (h : EvalArgsB wire prog frame es vs b1) (hle : b1.le b2) :
    EvalArgsB wire prog frame es vs b2 := by
  rcases h with ⟨c, he, hc⟩; exact ⟨c, he, RCost.le_trans hc hle⟩

theorem EvalEB.cast_val {wire prog frame e v1 v2 b} (h : EvalEB wire prog frame e v1 b) (heq : v1 = v2) :
    EvalEB wire prog frame e v2 b := heq ▸ h

theorem EvalTB.cast_val {wire prog frame e v1 v2 b} (h : EvalTB wire prog frame e v1 b) (heq : v1 = v2) :
    EvalTB wire prog frame e v2 b := heq ▸ h

theorem EvalEB.lit {wire prog frame} (v : Nat) (hv : v < 2048) :
    EvalEB wire prog frame (.lit v) (.word (BitVec.ofNat 64 v)) RCost.cLit :=
  ⟨_, .lit frame v hv, RCost.le_refl _⟩

theorem EvalEB.const_ {wire prog frame} (idx : Nat) (hi : idx < prog.consts.length) :
    EvalEB wire prog frame (.const_ idx) (.word (prog.consts[idx]'hi)) RCost.cLit :=
  ⟨_, .const_ frame idx hi, RCost.le_refl _⟩

theorem EvalEB.var {wire prog frame} (idx : Nat) (v : FVal)
    (hidx : idx < 2048) (hget : frame[idx]? = some (some v)) :
    EvalEB wire prog frame (.var idx) v RCost.cLit :=
  ⟨_, .var frame idx v hidx hget, RCost.le_refl _⟩

theorem EvalEB.unop_word {wire prog frame op e w b} (hne : op ≠ .tag)
    (he : EvalEB wire prog frame e (.word w) b) :
    EvalEB wire prog frame (.unop op e) (.word (evalUnopWord wire .zero op.code w)) b.unop := by
  rcases he with ⟨c, he, h1, h2, h3, h4, h5⟩
  exact ⟨_, .unop_word frame op e w c hne he,
    by unfold RCost.le RCost.unop; dsimp only; exact ⟨by omega, by omega, by omega, by omega, by omega⟩⟩

theorem EvalEB.unop_tag {wire prog frame e tag fs b}
    (he : EvalEB wire prog frame e (.ctor tag fs) b) :
    EvalEB wire prog frame (.unop .tag e) (.word (BitVec.ofNat 64 tag)) b.unop := by
  rcases he with ⟨c, he, h1, h2, h3, h4, h5⟩
  exact ⟨_, .unop_tag frame e tag fs c he,
    by unfold RCost.le RCost.unop; dsimp only; exact ⟨by omega, by omega, by omega, by omega, by omega⟩⟩

theorem EvalEB.binop {wire prog frame op e1 e2 a b b1 b2}
    (h1 : EvalEB wire prog frame e1 (.word a) b1)
    (h2 : EvalEB wire prog (frame ++ [none]) e2 (.word b) b2) :
    EvalEB wire prog frame (.binop op e1 e2) (.word (evalBinopWord op.code a b)) (b1.binop b2) := by
  rcases h1 with ⟨c1, he1, r1⟩; rcases h2 with ⟨c2, he2, r2⟩
  rcases r1 with ⟨s1, n1, ph1, ps1, pc1⟩; rcases r2 with ⟨s2, n2, ph2, ps2, pc2⟩
  exact ⟨_, .binop frame op e1 e2 a b c1 c2 he1 he2,
    by unfold RCost.le RCost.binop; dsimp only; exact ⟨by omega, by omega, by omega, by omega, by omega⟩⟩

theorem EvalEB.ctor0 {wire prog frame} (tag : Nat) (htag : tag < 128) :
    EvalEB wire prog frame (.ctor tag []) (.ctor tag []) RCost.cLit :=
  ⟨_, .ctor0 frame tag htag, RCost.le_refl _⟩

theorem EvalEB.ctorN {wire prog frame tag args vs b}
    (htag : tag < 128) (hge1 : 1 ≤ args.length) (hle11 : args.length ≤ 11)
    (ha : EvalArgsB wire prog frame args vs b) :
    EvalEB wire prog frame (.ctor tag args) (.ctor tag vs) (b.ctorN args.length) := by
  rcases ha with ⟨c, ha, s1, n1, ph1, ps1, pc1⟩
  exact ⟨_, .ctorN frame tag args vs c htag hge1 hle11 ha,
    by unfold RCost.le RCost.ctorN; dsimp only; exact ⟨by omega, by omega, by omega, by omega, by omega⟩⟩

theorem EvalEB.field {wire prog frame idx e tag fs b}
    (hidx : idx < 16) (hi : idx < fs.length)
    (he : EvalEB wire prog frame e (.ctor tag fs) b) :
    EvalEB wire prog frame (.field idx e) (fs[idx]'hi) b.unop := by
  rcases he with ⟨c, he, s1, n1, ph1, ps1, pc1⟩
  exact ⟨_, .field frame idx e tag fs c hidx hi he,
    by unfold RCost.le RCost.unop; dsimp only; exact ⟨by omega, by omega, by omega, by omega, by omega⟩⟩

theorem EvalEB.let_ {wire prog frame rhs body v res b1 b2}
    (h1 : EvalEB wire prog frame rhs v b1)
    (h2 : EvalEB wire prog (frame ++ [some v]) body res b2) :
    EvalEB wire prog frame (.let_ rhs body) res (b1.binop b2) := by
  rcases h1 with ⟨c1, he1, s1, n1, ph1, ps1, pc1⟩
  rcases h2 with ⟨c2, he2, s2, n2, ph2, ps2, pc2⟩
  exact ⟨_, .let_ frame rhs body v res c1 c2 he1 he2,
    by unfold RCost.le RCost.binop; dsimp only; exact ⟨by omega, by omega, by omega, by omega, by omega⟩⟩

theorem EvalEB.ite_true {wire prog frame cond thn els w res bc bt}
    (hc : EvalEB wire prog frame cond (.word w) bc) (hw : w ≠ 0#64)
    (ht : EvalEB wire prog frame thn res bt) :
    EvalEB wire prog frame (.ite cond thn els) res (bc.iteE bt) := by
  rcases hc with ⟨cc, hec, s1, n1, ph1, ps1, pc1⟩
  rcases ht with ⟨ct, het, s2, n2, ph2, ps2, pc2⟩
  exact ⟨_, .ite_true frame cond thn els w res cc ct hec hw het,
    by unfold RCost.le RCost.iteE; dsimp only; exact ⟨by omega, by omega, by omega, by omega, by omega⟩⟩

theorem EvalEB.ite_false {wire prog frame cond thn els res bc be}
    (hc : EvalEB wire prog frame cond (.word 0#64) bc)
    (he : EvalEB wire prog frame els res be) :
    EvalEB wire prog frame (.ite cond thn els) res (bc.iteE be) := by
  rcases hc with ⟨cc, hec, s1, n1, ph1, ps1, pc1⟩
  rcases he with ⟨ce, hee, s2, n2, ph2, ps2, pc2⟩
  exact ⟨_, .ite_false frame cond thn els res cc ce hec hee,
    by unfold RCost.le RCost.iteE; dsimp only; exact ⟨by omega, by omega, by omega, by omega, by omega⟩⟩

theorem EvalEB.ite_bool {wire prog frame cond thn els b v1 v2 bc bt be}
    (hc : EvalEB wire prog frame cond (.word (if b then 1#64 else 0#64)) bc)
    (ht : b = true → EvalEB wire prog frame thn v1 bt)
    (he : b = false → EvalEB wire prog frame els v2 be) :
    EvalEB wire prog frame (.ite cond thn els) (if b then v1 else v2) (bc.iteE (bt.lub be)) := by
  cases b with
  | true =>
    simpa using EvalEB.ite_true hc (by decide) ((ht rfl).mono (RCost.le_lub_left bt be))
  | false =>
    simpa using EvalEB.ite_false hc ((he rfl).mono (RCost.le_lub_right bt be))

theorem EvalEB.call {wire prog frame fnIdx args vs res ba bb}
    (hf : fnIdx < prog.fns.length) (har : args.length = (prog.fns[fnIdx]'hf).arity)
    (ha : EvalArgsB wire prog frame args vs ba)
    (hb : EvalTB wire prog (vs.map some) (prog.fns[fnIdx]'hf).body res bb) :
    EvalEB wire prog frame (.call fnIdx args) res (ba.callE args.length bb) := by
  rcases ha with ⟨ca, ha, s1, n1, ph1, ps1, pc1⟩
  rcases hb with ⟨cb, hb, s2, n2, ph2, ps2, pc2⟩
  exact ⟨_, .call frame fnIdx args vs res ca cb hf har ha hb,
    by unfold RCost.le RCost.callE; dsimp only; exact ⟨by omega, by omega, by omega, by omega, by omega⟩⟩

theorem EvalEB.mkClo {wire prog frame fnIdx caps capVals bc}
    (hf : fnIdx < prog.fns.length) (hcap : caps.length ≤ 4)
    (hc : EvalArgsB wire prog (frame ++ [none]) caps capVals bc) :
    EvalEB wire prog frame (.mkClo fnIdx caps) (.clo fnIdx capVals) (bc.mkCloE caps.length) := by
  rcases hc with ⟨cc, hc, s1, n1, ph1, ps1, pc1⟩
  exact ⟨_, .mkClo frame fnIdx caps capVals cc hf hcap hc,
    by unfold RCost.le RCost.mkCloE; dsimp only; exact ⟨by omega, by omega, by omega, by omega, by omega⟩⟩

theorem EvalEB.apply {wire prog frame fn args fnIdx caps argVals res bf ba bb}
    (hge1 : 1 ≤ args.length) (hle2 : args.length ≤ 2)
    (hfnE : EvalEB wire prog frame fn (.clo fnIdx caps) bf)
    (hargs : EvalArgsB wire prog (frame ++ [none]) args argVals ba)
    (hf : fnIdx < prog.fns.length) (hcap : caps.length ≤ 4)
    (har : caps.length + args.length = (prog.fns[fnIdx]'hf).arity)
    (hb : EvalTB wire prog ((caps ++ argVals).map some) (prog.fns[fnIdx]'hf).body res bb) :
    EvalEB wire prog frame (.apply fn args) res (RCost.applyE caps.length args.length bf ba bb) := by
  rcases hfnE with ⟨cf, hfnE, s1, n1, ph1, ps1, pc1⟩
  rcases hargs with ⟨ca, hargs, s2, n2, ph2, ps2, pc2⟩
  rcases hb with ⟨cb, hb, s3, n3, ph3, ps3, pc3⟩
  exact ⟨_, .apply frame fn args fnIdx caps argVals res cf ca cb hge1 hle2 hfnE hargs hf hcap har hb,
    by unfold RCost.le RCost.applyE; dsimp only; exact ⟨by omega, by omega, by omega, by omega, by omega⟩⟩

theorem EvalEB.arenaWord {wire prog frame body w bb}
    (hb : EvalEB wire prog (frame ++ [none]) body (.word w) bb) :
    EvalEB wire prog frame (.arenaWord body) (.word w) bb.arenaWordE := by
  rcases hb with ⟨cb, hb, s1, n1, ph1, ps1, pc1⟩
  exact ⟨_, .arenaWord frame body w cb hb,
    by unfold RCost.le RCost.arenaWordE; dsimp only; exact ⟨by omega, Nat.le_refl 0, by omega, by omega, by omega⟩⟩

theorem EvalEB.arenaDigest {wire prog frame body w0 w1 w2 w3 bb}
    (hb : EvalEB wire prog (frame ++ [none]) body (fDigest w0 w1 w2 w3) bb) :
    EvalEB wire prog frame (.arenaDigest body) (fDigest w0 w1 w2 w3) bb.arenaDigestE := by
  rcases hb with ⟨cb, hb, s1, n1, ph1, ps1, pc1⟩
  exact ⟨_, .arenaDigest frame body w0 w1 w2 w3 cb hb,
    by unfold RCost.le RCost.arenaDigestE; dsimp only; exact ⟨by omega, Nat.le_refl 9, by omega, by omega, by omega⟩⟩

theorem EvalTB.ret {wire prog frame e v be} (hnot : isTailCtrl e = false)
    (he : EvalEB wire prog frame e v be) :
    EvalTB wire prog frame e v (be.retT frame.length) := by
  rcases he with ⟨ce, he, s1, n1, ph1, ps1, pc1⟩
  exact ⟨_, .ret frame e v ce hnot he,
    by unfold RCost.le RCost.retT; dsimp only; exact ⟨by omega, by omega, by omega, by omega, by omega⟩⟩

theorem EvalTB.let_ {wire prog frame rhs body v res b1 b2}
    (h1 : EvalEB wire prog frame rhs v b1)
    (h2 : EvalTB wire prog (frame ++ [some v]) body res b2) :
    EvalTB wire prog frame (.let_ rhs body) res (RCost.letT frame.length b1 b2) := by
  rcases h1 with ⟨c1, he1, s1, n1, ph1, ps1, pc1⟩
  rcases h2 with ⟨c2, he2, s2, n2, ph2, ps2, pc2⟩
  exact ⟨_, .let_ frame rhs body v res c1 c2 he1 he2,
    by unfold RCost.le RCost.letT; dsimp only; exact ⟨by omega, by omega, by omega, by omega, by omega⟩⟩

theorem EvalTB.ite_true {wire prog frame cond thn els w res bc bt}
    (hc : EvalEB wire prog frame cond (.word w) bc) (hw : w ≠ 0#64)
    (ht : EvalTB wire prog frame thn res bt) :
    EvalTB wire prog frame (.ite cond thn els) res (RCost.iteT frame.length bc bt) := by
  rcases hc with ⟨cc, hec, s1, n1, ph1, ps1, pc1⟩
  rcases ht with ⟨ct, het, s2, n2, ph2, ps2, pc2⟩
  exact ⟨_, .ite_true frame cond thn els w res cc ct hec hw het,
    by unfold RCost.le RCost.iteT; dsimp only; exact ⟨by omega, by omega, by omega, by omega, by omega⟩⟩

theorem EvalTB.ite_false {wire prog frame cond thn els res bc be}
    (hc : EvalEB wire prog frame cond (.word 0#64) bc)
    (he : EvalTB wire prog frame els res be) :
    EvalTB wire prog frame (.ite cond thn els) res (RCost.iteT frame.length bc be) := by
  rcases hc with ⟨cc, hec, s1, n1, ph1, ps1, pc1⟩
  rcases he with ⟨ce, hee, s2, n2, ph2, ps2, pc2⟩
  exact ⟨_, .ite_false frame cond thn els res cc ce hec hee,
    by unfold RCost.le RCost.iteT; dsimp only; exact ⟨by omega, by omega, by omega, by omega, by omega⟩⟩

theorem EvalTB.ite_bool {wire prog frame cond thn els b v1 v2 bc bt be}
    (hc : EvalEB wire prog frame cond (.word (if b then 1#64 else 0#64)) bc)
    (ht : b = true → EvalTB wire prog frame thn v1 bt)
    (he : b = false → EvalTB wire prog frame els v2 be) :
    EvalTB wire prog frame (.ite cond thn els) (if b then v1 else v2)
      (RCost.iteT frame.length bc (bt.lub be)) := by
  cases b with
  | true =>
    simpa using EvalTB.ite_true hc (by decide) ((ht rfl).mono (RCost.le_lub_left bt be))
  | false =>
    simpa using EvalTB.ite_false hc ((he rfl).mono (RCost.le_lub_right bt be))

theorem EvalTB.tailCall {wire prog frame fnIdx args vs res ba bb}
    (hf : fnIdx < prog.fns.length) (har : args.length = (prog.fns[fnIdx]'hf).arity)
    (ha : EvalArgsB wire prog frame args vs ba)
    (hb : EvalTB wire prog (vs.map some) (prog.fns[fnIdx]'hf).body res bb) :
    EvalTB wire prog frame (.tailCall fnIdx args) res (RCost.tailCallT frame.length args.length ba bb) := by
  rcases ha with ⟨ca, ha, s1, n1, ph1, ps1, pc1⟩
  rcases hb with ⟨cb, hb, s2, n2, ph2, ps2, pc2⟩
  exact ⟨_, .tailCall frame fnIdx args vs res ca cb hf har ha hb,
    by unfold RCost.le RCost.tailCallT; dsimp only; exact ⟨by omega, by omega, by omega, by omega, by omega⟩⟩

theorem EvalArgsB.nil {wire prog frame} :
    EvalArgsB wire prog frame [] [] RCost.cNil :=
  ⟨_, .nil frame, RCost.le_refl _⟩

theorem EvalArgsB.cons {wire prog frame e es v vs b1 b2}
    (h1 : EvalEB wire prog frame e v b1)
    (h2 : EvalArgsB wire prog (frame ++ [none]) es vs b2) :
    EvalArgsB wire prog frame (e :: es) (v :: vs) (b1.consA b2) := by
  rcases h1 with ⟨c1, h1, s1, n1, ph1, ps1, pc1⟩
  rcases h2 with ⟨c2, h2, s2, n2, ph2, ps2, pc2⟩
  exact ⟨_, .cons frame e es v vs c1 c2 h1 h2,
    by unfold RCost.le RCost.consA; dsimp only; exact ⟨by omega, by omega, by omega, by omega, by omega⟩⟩

/-! ## Section 3: Overflow-Safe 64-Bit Arithmetic & Bitwise Bridges -/

theorem evalUnopWord_lnot_bool (wire : List UInt8) (b : Bool) :
    evalUnopWord wire .zero FUnop.lnot.code (if b then 1#64 else 0#64) =
      if !b then 1#64 else 0#64 := by
  cases b <;> rfl

theorem evalUnopWord_bnot (wire : List UInt8) (w : Word) :
    evalUnopWord wire .zero FUnop.bnot.code w = ~~~w := by
  unfold evalUnopWord FUnop.code
  rw [show (0xffffffffffffffff#64 : Word) = BitVec.allOnes 64 from rfl]
  exact BitVec.xor_allOnes

theorem evalUnopWord_toU8 (wire : List UInt8) (w : Word) :
    evalUnopWord wire .zero FUnop.toU8.code w = BitVec.ofNat 64 (w.toNat % 256) := by
  unfold evalUnopWord FUnop.code
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
  rw [show (255 : Nat) % 2 ^ 64 = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem evalUnopWord_toU32 (wire : List UInt8) (w : Word) :
    evalUnopWord wire .zero FUnop.toU32.code w = BitVec.ofNat 64 (w.toNat % 2 ^ 32) := by
  unfold evalUnopWord FUnop.code
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
  rw [show (0xFFFFFFFF : Nat) % 2 ^ 64 = 2 ^ 32 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem evalUnopWord_bswap32 (wire : List UInt8) (x : BitVec 32) :
    evalUnopWord wire .zero FUnop.bswap32.code (BitVec.ofNat 64 x.toNat) =
      BitVec.ofNat 64 (WrelaCore.Grammar.bswap32 x).toNat := by
  unfold evalUnopWord FUnop.code WrelaCore.Grammar.bswap32
  have hx : x.toNat < 2 ^ 32 := x.isLt
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_or, BitVec.toNat_and, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show x.toNat < 2 ^ 64 by omega)]
  have hm8 : ∀ k : Nat, k &&& 255 = k % 256 := fun k => by
    rw [show (255 : Nat) = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  change (((x.toNat >>> 24) &&& 255) ||| (((x.toNat >>> 16) &&& 255) <<< 8) % 2 ^ 64 |||
          (((x.toNat >>> 8) &&& 255) <<< 16) % 2 ^ 64 ||| ((x.toNat &&& 255) <<< 24) % 2 ^ 64) =
         (((x.toNat >>> 24) &&& 255) ||| (((x.toNat >>> 16) &&& 255) <<< 8) % 2 ^ 32 |||
          (((x.toNat >>> 8) &&& 255) <<< 16) % 2 ^ 32 ||| ((x.toNat &&& 255) <<< 24) % 2 ^ 32) % 2 ^ 64
  simp only [hm8, Nat.shiftLeft_eq]
  have m0 : (x.toNat >>> 24) % 256 < 256 := Nat.mod_lt _ (by decide)
  have m1 : (x.toNat >>> 16) % 256 < 256 := Nat.mod_lt _ (by decide)
  have m2 : (x.toNat >>> 8) % 256 < 256 := Nat.mod_lt _ (by decide)
  have m3 : x.toNat % 256 < 256 := Nat.mod_lt _ (by decide)
  generalize (x.toNat >>> 24) % 256 = b0 at m0 ⊢
  generalize (x.toNat >>> 16) % 256 = b1 at m1 ⊢
  generalize (x.toNat >>> 8) % 256 = b2 at m2 ⊢
  generalize x.toNat % 256 = b3 at m3 ⊢
  have h1 : b1 * 2 ^ 8 < 2 ^ 32 := Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right m1 (by decide)) (by decide)
  have h2 : b2 * 2 ^ 16 < 2 ^ 32 := Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right m2 (by decide)) (by decide)
  have h3 : b3 * 2 ^ 24 < 2 ^ 32 := Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right m3 (by decide)) (by decide)
  have h32lt64 : (2 : Nat) ^ 32 < 2 ^ 64 := by decide
  rw [Nat.mod_eq_of_lt (Nat.lt_trans h1 h32lt64),
      Nat.mod_eq_of_lt (Nat.lt_trans h2 h32lt64),
      Nat.mod_eq_of_lt (Nat.lt_trans h3 h32lt64),
      Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt h3]
  have hlt : (b0 ||| b1 * 2 ^ 8 ||| b2 * 2 ^ 16 ||| b3 * 2 ^ 24) < 2 ^ 64 := by
    have a0 : b0 < 2 ^ 32 := Nat.lt_trans m0 (by decide)
    have o1 := Nat.or_lt_two_pow a0 h1
    have o2 := Nat.or_lt_two_pow o1 h2
    have o3 := Nat.or_lt_two_pow o2 h3
    exact Nat.lt_trans o3 h32lt64
  rw [Nat.mod_eq_of_lt hlt]

theorem evalBinopWord_add32 (x y : BitVec 32) :
    evalBinopWord FBinop.add32.code (BitVec.ofNat 64 x.toNat) (BitVec.ofNat 64 y.toNat) =
      BitVec.ofNat 64 (x + y).toNat := by
  unfold evalBinopWord FBinop.code
  have hx := x.isLt; have hy := y.isLt
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [show (0xFFFFFFFF : Nat) % 2 ^ 64 = 2 ^ 32 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      Nat.mod_eq_of_lt (show x.toNat < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show y.toNat < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show x.toNat + y.toNat < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show (x.toNat + y.toNat) % 2 ^ 32 < 2 ^ 64 by omega)]

theorem evalBinopWord_srl32 (x : BitVec 32) (n : Nat) (hn : n < 32) :
    evalBinopWord FBinop.srl32.code (BitVec.ofNat 64 x.toNat) (BitVec.ofNat 64 n) =
      BitVec.ofNat 64 (x >>> n).toNat := by
  unfold evalBinopWord FBinop.code
  have hx := x.isLt
  have hult : BitVec.ult (BitVec.ofNat 64 n) 32#64 = true := by
    unfold BitVec.ult; simp only [BitVec.toNat_ofNat, decide_eq_true_eq]; omega
  simp only [hult, ↓reduceIte]
  apply BitVec.eq_of_toNat_eq
  change (((BitVec.ofNat 64 x.toNat &&& 0xFFFFFFFF#64) >>> ((BitVec.ofNat 64 n).toNat % 64))).toNat =
    (BitVec.ofNat 64 (x >>> n).toNat).toNat
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_and, BitVec.toNat_ofNat]
  rw [show (0xFFFFFFFF : Nat) % 2 ^ 64 = 2 ^ 32 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      Nat.mod_eq_of_lt (show x.toNat < 2 ^ 64 by omega), Nat.mod_eq_of_lt hx,
      Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show n < 64 by omega),
      Nat.shiftRight_eq_div_pow]
  have hdiv : x.toNat / 2 ^ n < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
  rw [Nat.mod_eq_of_lt hdiv]

theorem evalBinopWord_rotr32 (x : BitVec 32) (n : Nat) (hn1 : 0 < n) (hn2 : n < 32) :
    evalBinopWord FBinop.rotr32.code (BitVec.ofNat 64 x.toNat) (BitVec.ofNat 64 n) =
      BitVec.ofNat 64 (WrelaCore.Grammar.rotr32 x n).toNat := by
  unfold evalBinopWord FBinop.code WrelaCore.Grammar.rotr32
  have hx := x.isLt
  have hn31 : BitVec.ofNat 64 n &&& 31#64 = BitVec.ofNat 64 n := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
    rw [show (31 : Nat) % 2 ^ 64 = 2 ^ 5 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
        Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show n < 2 ^ 5 by omega)]
  have hne0 : (BitVec.ofNat 64 n == 0#64) = false := by
    simp only [beq_eq_false_iff_ne]
    intro h
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat] at this; omega
  have ha32 : BitVec.ofNat 64 x.toNat &&& 0xFFFFFFFF#64 = BitVec.ofNat 64 x.toNat := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
    rw [show (0xFFFFFFFF : Nat) % 2 ^ 64 = 2 ^ 32 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
        Nat.mod_eq_of_lt (show x.toNat < 2 ^ 64 by omega), Nat.mod_eq_of_lt hx]
  have hsub : (32#64 - BitVec.ofNat 64 n).toNat = 32 - n := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    have h1 : n % 2 ^ 64 = n := Nat.mod_eq_of_lt (by omega)
    rw [h1]; omega
  simp only [hn31, hne0, Bool.false_eq_true, ↓reduceIte, ha32, hsub]
  apply BitVec.eq_of_toNat_eq
  change ((((BitVec.ofNat 64 x.toNat >>> ((BitVec.ofNat 64 n).toNat % 64)) |||
            (BitVec.ofNat 64 x.toNat <<< ((32 - n) % 64))) &&& 0xFFFFFFFF#64)).toNat =
         (BitVec.ofNat 64 ((x >>> n) ||| (x <<< (32 - n))).toNat).toNat
  simp only [BitVec.toNat_and, BitVec.toNat_or, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft,
    BitVec.toNat_ofNat]
  rw [show (0xFFFFFFFF : Nat) % 2 ^ 64 = 2 ^ 32 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      Nat.mod_eq_of_lt (show x.toNat < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show n < 64 by omega),
      Nat.mod_eq_of_lt (show 32 - n < 64 by omega)]
  have h1 : (x.toNat >>> n) < 2 ^ 32 := by rw [Nat.shiftRight_eq_div_pow]; exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hx
  have h2 : (x.toNat <<< (32 - n)) % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have h3 : ((x.toNat >>> n) ||| (x.toNat <<< (32 - n)) % 2 ^ 32) < 2 ^ 64 :=
    Nat.lt_trans (Nat.or_lt_two_pow h1 h2) (by decide)
  rw [Nat.mod_eq_of_lt h3]
  have hModOr : ∀ a b : Nat, (a ||| b) % 2 ^ 32 = (a % 2 ^ 32) ||| (b % 2 ^ 32) := by
    intro a b
    rw [← Nat.and_two_pow_sub_one_eq_mod, ← Nat.and_two_pow_sub_one_eq_mod,
        ← Nat.and_two_pow_sub_one_eq_mod]
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and, Nat.testBit_or]
    cases (2 ^ 32 - 1 : Nat).testBit i <;> simp
  rw [hModOr, Nat.mod_eq_of_lt h1]
  have hMod64 : ((x.toNat <<< (32 - n)) % 2 ^ 64) % 2 ^ 32 = (x.toNat <<< (32 - n)) % 2 ^ 32 := by
    rw [show (2 : Nat) ^ 64 = 2 ^ 32 * 2 ^ 32 from rfl, Nat.mod_mul_left_mod]
  rw [hMod64]

theorem satAdd64_safe (a b : Nat) (ha : a ≤ U64_MAX) (_hb : b ≤ U64_MAX) :
    (if b > U64_MAX - a then U64_MAX else a + b) = satAdd64 a b := by
  unfold satAdd64 U64_MAX at *; split <;> omega

theorem satMul64_safe (a b : Nat) (_ha : a ≤ U64_MAX) (_hb : b ≤ U64_MAX) :
    (if a == 0 then 0 else if b > U64_MAX / a then U64_MAX else a * b) = satMul64 a b := by
  unfold satMul64
  by_cases ha0 : a = 0
  · subst ha0; simp
  · have hpos : 0 < a := Nat.pos_of_ne_zero ha0
    simp only [beq_iff_eq, ha0, ↓reduceIte]
    by_cases hgt : b > U64_MAX / a
    · simp only [hgt, ↓reduceIte]
      have hmul : U64_MAX < a * b := by
        have h1 : U64_MAX / a + 1 ≤ b := hgt
        have h2 : U64_MAX < a * (U64_MAX / a + 1) := by
          have := Nat.div_add_mod U64_MAX a
          have := Nat.mod_lt U64_MAX hpos
          rw [Nat.mul_add, Nat.mul_one]; omega
        exact Nat.lt_of_lt_of_le h2 (Nat.mul_le_mul_left a h1)
      omega
    · simp only [hgt, ↓reduceIte]
      have hle : a * b ≤ U64_MAX := by
        have h1 : b ≤ U64_MAX / a := Nat.le_of_not_lt hgt
        exact Nat.le_trans (Nat.mul_le_mul_left a h1) (Nat.mul_div_le U64_MAX a)
      omega

theorem scanNumber_ovf_safe (val base d : Nat) (hbase : 0 < base) (hd : d ≤ U64_MAX) :
    decide (val > (U64_MAX - d) / base) = decide (val * base + d ≥ 2 ^ 64) := by
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  unfold U64_MAX at *
  constructor
  · intro hgt
    have h1 : (2 ^ 64 - 1 - d) / base + 1 ≤ val := hgt
    have h2 : 2 ^ 64 - 1 - d < ((2 ^ 64 - 1 - d) / base + 1) * base := by
      have := Nat.div_add_mod (2 ^ 64 - 1 - d) base
      have := Nat.mod_lt (2 ^ 64 - 1 - d) hbase
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm ((2 ^ 64 - 1 - d) / base) base]; omega
    have h3 : ((2 ^ 64 - 1 - d) / base + 1) * base ≤ val * base := Nat.mul_le_mul_right base h1
    omega
  · intro hge
    match Nat.lt_or_ge ((2 ^ 64 - 1 - d) / base) val with
    | .inl h => exact h
    | .inr h1 =>
      have h2 : val * base ≤ (2 ^ 64 - 1 - d) / base * base := Nat.mul_le_mul_right base h1
      have h3 : (2 ^ 64 - 1 - d) / base * base ≤ 2 ^ 64 - 1 - d := Nat.div_mul_le_self _ _
      omega

theorem absNeg64_safe (u : Word) (h : u.toNat ≥ 2 ^ 63) :
    (0#64 - u).toNat = 2 ^ 64 - u.toNat := by
  have hu := u.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem negMod64_safe (an : Nat) (h : an ≤ 2 ^ 63) :
    BitVec.ofNat 64 ((2 ^ 64 - an) % 2 ^ 64) = 0#64 - BitVec.ofNat 64 an := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  by_cases ha0 : an = 0
  · subst ha0; decide
  · omega

theorem deployEffects_sat_safe (m h : Nat) :
    min 64 (satMul64 (max 1 m) (satAdd64 h 1)) = min 64 (max 1 m * (h + 1)) := by
  unfold satMul64 satAdd64 U64_MAX
  by_cases h1 : h + 1 ≤ 2 ^ 64 - 1
  · have hm : min (h + 1) (2 ^ 64 - 1) = h + 1 := by omega
    rw [hm]; omega
  · have hm : min (h + 1) (2 ^ 64 - 1) = 2 ^ 64 - 1 := by omega
    rw [hm]
    have hge1 : 1 ≤ max 1 m := Nat.le_max_left 1 m
    have hge64a : 64 ≤ max 1 m * (2 ^ 64 - 1) :=
      Nat.le_trans (by decide) (Nat.mul_le_mul_right _ hge1)
    have hge64b : 64 ≤ max 1 m * (h + 1) :=
      Nat.le_trans (by omega) (Nat.mul_le_mul_left (max 1 m) (show 2 ^ 64 - 1 ≤ h + 1 by omega)) |> Nat.le_trans hge64a
    omega

/-! ## Section 4: Canonical `FVal` Encodings (`Enc`) -/

def encWord (w : Word) : FVal := .word w
def encBool (b : Bool) : FVal := .word (if b then 1#64 else 0#64)
def encNat (n : Nat) : FVal := .word (BitVec.ofNat 64 n)
def encU8 (b : UInt8) : FVal := .word (BitVec.ofNat 64 b.toNat)
def encBV32 (x : BitVec 32) : FVal := .word (BitVec.ofNat 64 x.toNat)
def encUnit (_ : Unit) : FVal := .word 0#64

def encOpt {α : Type} (enc : α → FVal) : Option α → FVal
  | none => .ctor 0 []
  | some a => .ctor 1 [enc a]

noncomputable def encList {α : Type} (enc : α → FVal) : List α → FVal
  | [] => .ctor 0 []
  | a :: tl => .ctor 1 [enc a, encList enc tl]

def encProd {α β : Type} (encA : α → FVal) (encB : β → FVal) (p : α × β) : FVal :=
  .ctor 0 [encA p.1, encB p.2]

def encDigest (d : Digest) : FVal :=
  fDigest d.1 d.2.1 d.2.2.1 d.2.2.2

theorem encDigest_eq_prod (d : Digest) :
    encDigest d = encProd encWord (encProd encWord (encProd encWord encWord)) d := rfl

def encWTok : WTok → FVal
  | .word h => .ctor 0 [encDigest h]
  | .num v => .ctor 1 [.word v]
  | .str h => .ctor 2 [encDigest h]
  | .child al bid => .ctor 3 [encDigest al, encDigest bid]
  | .op c => .ctor 4 [encU8 c]
  | .pun c => .ctor 5 [encU8 c]

def encShaState (s : ShaState) : FVal :=
  .ctor 0 [encBV32 s.h0, encBV32 s.h1, encBV32 s.h2, encBV32 s.h3,
           encBV32 s.h4, encBV32 s.h5, encBV32 s.h6, encBV32 s.h7]

def encBudget5 (b : Budget5) : FVal :=
  .ctor 0 [.word b.ln, .word b.ld, .word b.lm, .word b.qm, .word b.cv]

def encDecodedTlvItem (it : ExtendedSpec.DecodedTlvItem) : FVal :=
  .ctor 0 [.word it.tag, encOpt encDigest it.nameHash, encList encWord it.words]

def encDecodedBehaviorTlv (h : ExtendedSpec.DecodedBehaviorTlv) : FVal :=
  .ctor 0 [.word h.specKindTag, .word h.stratLevel, encBool h.productiveStream,
           .word h.recoverSteps, encBool h.hasHyperproperty, encBool h.hasPersistBarrier,
           encBool h.hasOde, encList encDigest h.secretFields, encList encDigest h.linearTypes,
           encList (encProd encDigest encWord) h.externPorts, encList encDecodedTlvItem h.items]

def encDecodedBeh (b : DecodedBeh) : FVal :=
  .ctor 0 [encDecodedBehaviorTlv b.header,
           encList (encProd encWord (encList encWTok)) b.items]

def encDecodedDep (d : DecodedDep) : FVal :=
  .ctor 0 [encBudget5 d.pbud, .word d.peff, encOpt encBudget5 d.sw5,
           encList (encProd encDigest (encList encWTok)) d.streams,
           encList (encProd encBudget5 encWord) d.cbuds,
           encList (encProd encDigest (encList encWTok)) d.inls,
           encList (encList encWTok) d.deps]

noncomputable def encTokChunk : TokChunk → FVal
  | .empty => .ctor 0 []
  | .single t => .ctor 1 [encWTok t]
  | .cat a b => .ctor 2 [encTokChunk a, encTokChunk b]

def encParenFrame (f : ParenFrame) : FVal :=
  .ctor 0 [encBool f.isCall, encOpt encWTok f.prev, encOpt encWTok f.prev2,
           encNat f.minPrec, encBool f.hasComma, encBool f.hasTokens,
           encOpt encWTok f.lastTok, encOpt encWTok f.prevLast,
           encNat f.bDepth, encNat f.cDepth, encTokChunk f.chunk]

def encBudgetDim : BudgetDim → FVal
  | .len nm => .ctor 0 [encDigest nm]
  | .param nm => .ctor 1 [encDigest nm]

def encBudgetTerm : BudgetTerm → FVal
  | .const c => .ctor 0 [.word c]
  | .linear n d a => .ctor 1 [.word n, .word d, encBudgetDim a]
  | .quad c a b => .ctor 2 [.word c, encBudgetDim a, encBudgetDim b]
  | .log c a => .ctor 3 [.word c, encBudgetDim a]
  | .nlog n d a b => .ctor 4 [.word n, .word d, encBudgetDim a, encBudgetDim b]

def encDeployAcc (a : DeployAcc) : FVal :=
  .ctor 0 [encList encWTok a.bsRev, encList encWTok a.tgRev, encList encWTok a.opRev,
           encList encWTok a.crRev, encList encWTok a.rqRev, encList encWTok a.tl,
           encList encWTok a.dlRev, encList encWTok a.tp, encNat a.nSteps, encNat a.nEff]

def encBlockMeta (b : BlockMeta) : FVal :=
  .ctor 0 [encList encWTok b.toks, encList (encList encWTok) b.clauses,
           encOpt (encList encBudgetTerm) b.withinTerms, encList encWTok b.reqVocabs,
           encList (encProd encWTok encWTok) b.usesComp, encNat b.nSteps, encNat b.nEff]

def encBlockAcc (a : BlockAcc) : FVal :=
  .ctor 0 [encList (encList encWTok) a.buckets, encOpt encWTok a.tieVal, encOpt encWTok a.maxHops,
           encBool a.hasWithin, encOpt (encList encBudgetTerm) a.withinTerms,
           encList encWTok a.reqVocabs, encList (encProd encWTok encWTok) a.usesComp,
           encNat a.nSteps, encNat a.nEff]

def encNormTop : NormTop → FVal
  | .deploy nm ts ns ne => .ctor 0 [encWTok nm, encList encWTok ts, encNat ns, encNat ne]
  | .block k nm bm => .ctor 1 [encWTok k, encWTok nm, encBlockMeta bm]
  | .vocab nm ts => .ctor 2 [encWTok nm, encList encWTok ts]
  | .other ts => .ctor 3 [encList encWTok ts]

def encCoefficients (c : Coefficients) : FVal :=
  .ctor 0 [encNat c.num, encNat c.den, encNat c.log, encNat c.quad, encNat c.base]

def encBudgetClauses (b : BudgetClauses) : FVal :=
  .ctor 0 [encOpt (encList encBudgetTerm) b.steps, encOpt (encList encBudgetTerm) b.fallback,
           encOpt encWord b.effects, encBool b.inlineV3]

def encRoundtripInput (inp : RoundtripInput) : FVal :=
  .ctor 0 [encList encU8 inp.srcBytes, encList (encList encU8) inp.vocabSrcs,
           encList encU8 inp.behTlv, encList encU8 inp.depTlv,
           encList (encProd encDigest (encList encU8)) inp.childTlvs,
           encList encU8 inp.defaults]

/-! ## Section 5: Pure Semantic Equivalences (`flattenChunk`, `decodeTlvBytesToWords`, `decodeRoundtripInput`) -/

/-- Structural node count of a `TokChunk` rope (matches `flattenChunk.size`). -/
noncomputable def tokChunkSize : TokChunk → Nat
  | .empty => 1
  | .single _ => 1
  | .cat a b => 1 + tokChunkSize a + tokChunkSize b

noncomputable def tokChunkWorkSize : List TokChunk → Nat
  | [] => 0
  | c :: cs => tokChunkSize c + tokChunkWorkSize cs

/-- Fuel-free worklist flattener (terminates structurally on `tokChunkWorkSize`). -/
noncomputable def flattenChunkWork (work : List TokChunk) (acc : List WTok) : List WTok :=
  match work with
  | [] => acc.reverse
  | .empty :: rest => flattenChunkWork rest acc
  | .single t :: rest => flattenChunkWork rest (t :: acc)
  | .cat a b :: rest => flattenChunkWork (a :: b :: rest) acc
termination_by tokChunkWorkSize work
decreasing_by all_goals (simp [tokChunkWorkSize, tokChunkSize]; try omega)

private theorem flattenChunk_go_eq (fuel : Nat) (work : List TokChunk) (acc : List WTok)
    (hfuel : tokChunkWorkSize work ≤ fuel) :
    flattenChunk.go fuel work acc = flattenChunkWork work acc := by
  induction fuel generalizing work acc with
  | zero =>
    cases work with
    | nil => simp [flattenChunk.go, flattenChunkWork]
    | cons c cs => cases c <;> simp [tokChunkWorkSize, tokChunkSize] at hfuel
  | succ f ih =>
    cases work with
    | nil => simp [flattenChunk.go, flattenChunkWork]
    | cons c cs =>
      cases c with
      | empty =>
        simp only [flattenChunk.go, flattenChunkWork]
        exact ih cs acc (by simp only [tokChunkWorkSize, tokChunkSize] at hfuel ⊢; omega)
      | single t =>
        simp only [flattenChunk.go, flattenChunkWork]
        exact ih cs (t :: acc) (by simp only [tokChunkWorkSize, tokChunkSize] at hfuel ⊢; omega)
      | cat a b =>
        simp only [flattenChunk.go, flattenChunkWork]
        exact ih (a :: b :: cs) acc (by simp only [tokChunkWorkSize, tokChunkSize] at hfuel ⊢; omega)

private theorem flattenChunk_size_eq (c : TokChunk) :
    flattenChunk.size c = tokChunkSize c := by
  induction c with
  | empty => rfl
  | single _ => rfl
  | cat a b iha ihb => simp [flattenChunk.size, tokChunkSize, iha, ihb]

theorem flattenChunkWork_eq (c : TokChunk) :
    flattenChunkWork [c] [] = flattenChunk c := by
  unfold flattenChunk
  rw [flattenChunk_size_eq]
  exact (flattenChunk_go_eq (tokChunkSize c + 1) [c] [] (by simp [tokChunkWorkSize])).symm

private theorem nat_or_mul_two_pow (k a b : Nat) (ha : a < 2 ^ k) :
    a ||| (b * 2 ^ k) = a + b * 2 ^ k := by
  induction k generalizing a with
  | zero =>
    have ha0 : a = 0 := by simp at ha; omega
    subst ha0; simp
  | succ k ih =>
    have hmul : b * 2 ^ (k + 1) = 2 * (b * 2 ^ k) := by
      rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm (b * 2 ^ k) 2]
    rw [hmul]
    have hmod : (a ||| (2 * (b * 2 ^ k))) % 2 = a % 2 := by
      have ht := Nat.testBit_or a (2 * (b * 2 ^ k)) 0
      simp only [Nat.testBit_zero] at ht
      have hev : 2 * (b * 2 ^ k) % 2 = 0 := by omega
      rw [hev] at ht
      have h0 : decide ((a ||| 2 * (b * 2 ^ k)) % 2 = 1) = decide (a % 2 = 1) := by simp [ht]
      have hm1 : (a ||| 2 * (b * 2 ^ k)) % 2 < 2 := Nat.mod_lt _ (by decide)
      have hm2 : a % 2 < 2 := Nat.mod_lt _ (by decide)
      by_cases h1 : a % 2 = 1
      · rw [h1] at h0; simp only [decide_true, decide_eq_true_eq] at h0; omega
      · rw [decide_eq_false h1] at h0; simp only [decide_eq_false_iff_not] at h0; omega
    have hdiv : (a ||| (2 * (b * 2 ^ k))) / 2 = (a / 2) ||| (b * 2 ^ k) := by
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_div_two, Nat.testBit_or, Nat.testBit_or, ← Nat.testBit_div_two a i,
          ← Nat.testBit_div_two (2 * (b * 2 ^ k)) i]
      have h2 : 2 * (b * 2 ^ k) / 2 = b * 2 ^ k := by omega
      rw [h2]
    have ha' : a / 2 < 2 ^ k := by rw [Nat.pow_succ] at ha; omega
    have hih := ih (a / 2) ha'
    omega

private theorem pack8_or_eq_add (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    (b0.toNat |||
     (b1.toNat <<< 8) |||
     (b2.toNat <<< 16) |||
     (b3.toNat <<< 24) |||
     (b4.toNat <<< 32) |||
     (b5.toNat <<< 40) |||
     (b6.toNat <<< 48) |||
     (b7.toNat <<< 56)) =
    b0.toNat + b1.toNat * 2 ^ 8 + b2.toNat * 2 ^ 16 + b3.toNat * 2 ^ 24 +
    b4.toNat * 2 ^ 32 + b5.toNat * 2 ^ 40 + b6.toNat * 2 ^ 48 + b7.toNat * 2 ^ 56 := by
  have h0 := b0.toNat_lt; have h1 := b1.toNat_lt; have h2 := b2.toNat_lt; have h3 := b3.toNat_lt
  have h4 := b4.toNat_lt; have h5 := b5.toNat_lt; have h6 := b6.toNat_lt; have h7 := b7.toNat_lt
  simp only [Nat.shiftLeft_eq]
  rw [nat_or_mul_two_pow 8 _ _ (by omega),
      nat_or_mul_two_pow 16 _ _ (by omega),
      nat_or_mul_two_pow 24 _ _ (by omega),
      nat_or_mul_two_pow 32 _ _ (by omega),
      nat_or_mul_two_pow 40 _ _ (by omega),
      nat_or_mul_two_pow 48 _ _ (by omega),
      nat_or_mul_two_pow 56 _ _ (by omega)]

private theorem decodeTlvBytesToWords_go_eq : ∀ (rem : List UInt8) (acc : List Word),
    (ExtendedSpec.decodeTlvBytesToWords rem).map (acc.reverse ++ ·) = bytesToWordsLE.go rem acc
  | [], acc => by simp [ExtendedSpec.decodeTlvBytesToWords, bytesToWordsLE.go]
  | [_], _ => rfl
  | [_, _], _ => rfl
  | [_, _, _], _ => rfl
  | [_, _, _, _], _ => rfl
  | [_, _, _, _, _], _ => rfl
  | [_, _, _, _, _, _], _ => rfl
  | [_, _, _, _, _, _, _], _ => rfl
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: tl, acc => by
    simp only [ExtendedSpec.decodeTlvBytesToWords, bytesToWordsLE.go, Option.map_map, pack8_or_eq_add]
    rw [← decodeTlvBytesToWords_go_eq tl (_ :: acc)]
    cases ExtendedSpec.decodeTlvBytesToWords tl with
    | none => rfl
    | some xs => simp [List.reverse_cons, List.append_assoc]

/-- `ExtendedSpec.decodeTlvBytesToWords` agrees identically with `Grammar.bytesToWordsLE`. -/
theorem decodeTlvBytesToWords_eq_bytesToWordsLE (bs : List UInt8) :
    ExtendedSpec.decodeTlvBytesToWords bs = bytesToWordsLE bs := by
  have h := decodeTlvBytesToWords_go_eq bs []
  unfold bytesToWordsLE
  rw [← h]
  cases ExtendedSpec.decodeTlvBytesToWords bs <;> rfl

/-! ## Section 6: Exact Wire Decoder for `encodeRoundtripInput` -/

def wireByteAt (wire : List UInt8) (pos : Nat) : UInt8 :=
  wire[pos]?.getD 0

def wireU64At (wire : List UInt8) (pos : Nat) : Word :=
  let b (i : Nat) : Nat := (wireByteAt wire (pos + i)).toNat
  BitVec.ofNat 64
    (b 0 + b 1 * 2 ^ 8 + b 2 * 2 ^ 16 + b 3 * 2 ^ 24 +
     b 4 * 2 ^ 32 + b 5 * 2 ^ 40 + b 6 * 2 ^ 48 + b 7 * 2 ^ 56)

noncomputable def wireSliceBytes (wire : List UInt8) (pos len : Nat) : List UInt8 :=
  let rec go (k : Nat) (acc : List UInt8) : List UInt8 :=
    match k with
    | 0 => acc
    | k' + 1 => go k' (wireByteAt wire (pos + k') :: acc)
  go len []

def pad8Len (n : Nat) : Nat :=
  let r := n % 8
  if r == 0 then n else n + (8 - r)

noncomputable def wireReadVocabs (wire : List UInt8) (cnt pos : Nat) (accRev : List (List UInt8)) :
    List (List UInt8) × Nat :=
  match cnt with
  | 0 => (accRev.reverse, pos)
  | k + 1 =>
    let vlen := (wireU64At wire pos).toNat
    let bs := wireSliceBytes wire (pos + 8) vlen
    wireReadVocabs wire k (pos + 8 + pad8Len vlen) (bs :: accRev)

noncomputable def wireReadChildren (wire : List UInt8) (cnt pos : Nat)
    (accRev : List (Digest × List UInt8)) : List (Digest × List UInt8) × Nat :=
  match cnt with
  | 0 => (accRev.reverse, pos)
  | k + 1 =>
    let d0 := wireU64At wire pos
    let d1 := wireU64At wire (pos + 8)
    let d2 := wireU64At wire (pos + 16)
    let d3 := wireU64At wire (pos + 24)
    let clen := (wireU64At wire (pos + 32)).toNat
    let bs := wireSliceBytes wire (pos + 40) clen
    wireReadChildren wire k (pos + 40 + pad8Len clen) (((d0, d1, d2, d3), bs) :: accRev)

private def decodeChildren (wire src beh dep : List UInt8) (chCnt defLen : Nat)
    (voc : List (List UInt8) × Nat) : RoundtripInput :=
  let ch := wireReadChildren wire chCnt voc.2 []
  { srcBytes := src, vocabSrcs := voc.1, behTlv := beh, depTlv := dep,
    childTlvs := ch.1, defaults := wireSliceBytes wire ch.2 defLen }

private def decodePayload (wire : List UInt8) (srcLen behLen depLen vocCnt chCnt defLen : Nat) :
    RoundtripInput :=
  let p1 := 48 + pad8Len srcLen
  let p2 := p1 + pad8Len behLen
  let p3 := p2 + pad8Len depLen
  decodeChildren wire (wireSliceBytes wire 48 srcLen) (wireSliceBytes wire p1 behLen)
    (wireSliceBytes wire p2 depLen) chCnt defLen (wireReadVocabs wire vocCnt p3 [])

def decodeRoundtripWire (wire : List UInt8) : RoundtripInput :=
  decodePayload wire (wireU64At wire 0).toNat (wireU64At wire 8).toNat
    (wireU64At wire 16).toNat (wireU64At wire 24).toNat
    (wireU64At wire 32).toNat (wireU64At wire 40).toNat

private theorem pad8_length (bs : List UInt8) : (pad8 bs).length = pad8Len bs.length := by
  unfold pad8 pad8Len
  dsimp only
  split <;> simp

private theorem wireByteAt_append_left (a b : List UInt8) (i : Nat) (hi : i < a.length) :
    wireByteAt (a ++ b) i = a[i]'hi := by
  unfold wireByteAt
  rw [List.getElem?_append_left hi, List.getElem?_eq_getElem hi, Option.getD_some]

private theorem wireByteAt_middle (pre mid suf : List UInt8) (i : Nat) (hi : i < mid.length) :
    wireByteAt (pre ++ mid ++ suf) (pre.length + i) = mid[i]'hi := by
  rw [List.append_assoc]
  unfold wireByteAt
  rw [List.getElem?_append_right (Nat.le_add_right pre.length i), Nat.add_sub_cancel_left,
      List.getElem?_append_left hi, List.getElem?_eq_getElem hi, Option.getD_some]

private theorem wireSliceBytes_eq (pre mid suf : List UInt8) :
    wireSliceBytes (pre ++ mid ++ suf) pre.length mid.length = mid := by
  unfold wireSliceBytes
  suffices h : ∀ k (hk : k ≤ mid.length) (acc : List UInt8),
      wireSliceBytes.go (pre ++ mid ++ suf) pre.length k acc = mid.take k ++ acc by
    simpa using h mid.length (Nat.le_refl _) []
  intro k
  induction k with
  | zero => intro _ acc; simp [wireSliceBytes.go]
  | succ k' ih =>
    intro hk acc
    simp only [wireSliceBytes.go]
    rw [wireByteAt_middle pre mid suf k' (by omega), ih (by omega)]
    rw [List.take_succ_eq_append_getElem (by omega), List.append_assoc, List.singleton_append]

private theorem wireSliceBytes_pad8 (pre bs suf : List UInt8) :
    wireSliceBytes (pre ++ pad8 bs ++ suf) pre.length bs.length = bs := by
  unfold pad8
  dsimp only
  split
  · exact wireSliceBytes_eq pre bs suf
  · have hEq : pre ++ (bs ++ List.replicate (8 - bs.length % 8) 0) ++ suf =
        pre ++ bs ++ (List.replicate (8 - bs.length % 8) 0 ++ suf) := by
      simp [List.append_assoc]
    rw [hEq]
    exact wireSliceBytes_eq pre bs _

private theorem wireU64At_encode (pre suf : List UInt8) (v : Word) :
    wireU64At (pre ++ encodeU64LE v ++ suf) pre.length = v := by
  unfold wireU64At encodeU64LE
  let mid : List UInt8 := [
      UInt8.ofNat (v.toNat % 256),
      UInt8.ofNat (v.toNat / 2 ^ 8 % 256),
      UInt8.ofNat (v.toNat / 2 ^ 16 % 256),
      UInt8.ofNat (v.toNat / 2 ^ 24 % 256),
      UInt8.ofNat (v.toNat / 2 ^ 32 % 256),
      UInt8.ofNat (v.toNat / 2 ^ 40 % 256),
      UInt8.ofNat (v.toNat / 2 ^ 48 % 256),
      UInt8.ofNat (v.toNat / 2 ^ 56 % 256)]
  have hAt : ∀ i (hi : i < 8), wireByteAt (pre ++ mid ++ suf) (pre.length + i) = mid[i]'hi :=
    fun i hi => wireByteAt_middle pre mid suf i hi
  change BitVec.ofNat 64
    ((wireByteAt (pre ++ mid ++ suf) (pre.length + 0)).toNat +
     (wireByteAt (pre ++ mid ++ suf) (pre.length + 1)).toNat * 2 ^ 8 +
     (wireByteAt (pre ++ mid ++ suf) (pre.length + 2)).toNat * 2 ^ 16 +
     (wireByteAt (pre ++ mid ++ suf) (pre.length + 3)).toNat * 2 ^ 24 +
     (wireByteAt (pre ++ mid ++ suf) (pre.length + 4)).toNat * 2 ^ 32 +
     (wireByteAt (pre ++ mid ++ suf) (pre.length + 5)).toNat * 2 ^ 40 +
     (wireByteAt (pre ++ mid ++ suf) (pre.length + 6)).toNat * 2 ^ 48 +
     (wireByteAt (pre ++ mid ++ suf) (pre.length + 7)).toNat * 2 ^ 56) = v
  rw [hAt 0 (by decide), hAt 1 (by decide), hAt 2 (by decide), hAt 3 (by decide),
      hAt 4 (by decide), hAt 5 (by decide), hAt 6 (by decide), hAt 7 (by decide)]
  apply BitVec.eq_of_toNat_eq
  have hv := v.isLt
  have hu : ∀ n : Nat, (UInt8.ofNat (n % 256)).toNat = n % 256 := fun n => by
    show (BitVec.ofNat 8 (n % 256)).toNat = n % 256
    exact Nat.mod_eq_of_lt (Nat.mod_lt n (by decide : 0 < 256))
  simp only [mid, List.getElem_cons_zero, List.getElem_cons_succ, hu, BitVec.toNat_ofNat]
  omega

private noncomputable def encodeVocabs : List (List UInt8) → List UInt8
  | [] => []
  | v :: vs => encodeU64LE (BitVec.ofNat 64 v.length) ++ (pad8 v ++ encodeVocabs vs)

private theorem foldl_encodeVocabs (vs : List (List UInt8)) (acc : List UInt8) :
    vs.foldl (fun a v => a ++ encodeU64LE (BitVec.ofNat 64 v.length) ++ pad8 v) acc =
      acc ++ encodeVocabs vs := by
  induction vs generalizing acc with
  | nil => simp [encodeVocabs]
  | cons v tl ih =>
    simp only [List.foldl_cons, encodeVocabs, ih]
    simp [List.append_assoc]

private noncomputable def encodeChildren : List (Digest × List UInt8) → List UInt8
  | [] => []
  | (d, cb) :: cs =>
    encodeU64LE d.1 ++ (encodeU64LE d.2.1 ++ (encodeU64LE d.2.2.1 ++ (encodeU64LE d.2.2.2 ++
    (encodeU64LE (BitVec.ofNat 64 cb.length) ++ (pad8 cb ++ encodeChildren cs)))))

private theorem foldl_encodeChildren (cs : List (Digest × List UInt8)) (acc : List UInt8) :
    cs.foldl (fun a (d, cb) =>
      a ++ encodeU64LE d.1 ++ encodeU64LE d.2.1 ++ encodeU64LE d.2.2.1 ++ encodeU64LE d.2.2.2 ++
      encodeU64LE (BitVec.ofNat 64 cb.length) ++ pad8 cb) acc =
      acc ++ encodeChildren cs := by
  induction cs generalizing acc with
  | nil => simp [encodeChildren]
  | cons p tl ih =>
    rcases p with ⟨d, cb⟩
    simp only [List.foldl_cons, encodeChildren, ih]
    simp [List.append_assoc]

private theorem encodeU64LE_length (w : Word) : (encodeU64LE w).length = 8 := rfl

private theorem wireU64At_head {wire pre suf : List UInt8} {w : Word} {n : Nat}
    (hw : wire = pre ++ (encodeU64LE w ++ suf)) (hn : pre.length = n) :
    wireU64At wire n = w := by
  rw [hw, ← hn, ← List.append_assoc, wireU64At_encode]

private theorem wireSliceBytes_head {wire pre bs suf : List UInt8} {n : Nat}
    (hw : wire = pre ++ (pad8 bs ++ suf)) (hn : pre.length = n) :
    wireSliceBytes wire n bs.length = bs := by
  rw [hw, ← hn, ← List.append_assoc, wireSliceBytes_pad8]

private theorem wire_shift {wire pre mid suf : List UInt8}
    (hw : wire = pre ++ (mid ++ suf)) :
    wire = (pre ++ mid) ++ suf := by
  rw [hw, List.append_assoc]

private theorem wireReadVocabs_eq (pre suf : List UInt8) (vs : List (List UInt8))
    (accRev : List (List UInt8))
    (hLen : ∀ v ∈ vs, v.length < 2 ^ 64) :
    wireReadVocabs (pre ++ encodeVocabs vs ++ suf) vs.length pre.length accRev =
      (accRev.reverse ++ vs, pre.length + (encodeVocabs vs).length) := by
  induction vs generalizing pre accRev with
  | nil => simp only [List.length_nil, encodeVocabs, wireReadVocabs, List.append_nil, Nat.add_zero]
  | cons v tl ih =>
    simp only [List.length_cons, wireReadVocabs, encodeVocabs]
    have hvLt : v.length < 2 ^ 64 := hLen v (List.mem_cons_self ..)
    generalize hFull : pre ++ (encodeU64LE (BitVec.ofNat 64 v.length) ++ (pad8 v ++ encodeVocabs tl)) ++ suf = full
    have hw0 : full = pre ++ (encodeU64LE (BitVec.ofNat 64 v.length) ++ (pad8 v ++ (encodeVocabs tl ++ suf))) := by
      rw [← hFull, List.append_assoc, List.append_assoc, List.append_assoc]
    have hu : (wireU64At full pre.length).toNat = v.length := by
      rw [wireU64At_head hw0 rfl]; simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hvLt]
    have hw1 := wire_shift hw0
    have hp1 : (pre ++ encodeU64LE (BitVec.ofNat 64 v.length)).length = pre.length + 8 := by
      rw [List.length_append, encodeU64LE_length]
    have hbs : wireSliceBytes full (pre.length + 8) v.length = v :=
      wireSliceBytes_head hw1 hp1
    have hw2 := wire_shift hw1
    have hp2 : (pre ++ encodeU64LE (BitVec.ofNat 64 v.length) ++ pad8 v).length = pre.length + 8 + pad8Len v.length := by
      rw [List.length_append, hp1, pad8_length]
    have hEq3 : full = (pre ++ encodeU64LE (BitVec.ofNat 64 v.length) ++ pad8 v) ++ encodeVocabs tl ++ suf := by
      exact wire_shift hw2
    rw [hu, hbs, hEq3, ← hp2, ih _ (v :: accRev) (fun u hu => hLen u (List.mem_cons_of_mem v hu))]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append, hp2,
      List.length_append, encodeU64LE_length, pad8_length]
    congr 1; omega

private theorem wireReadChildren_eq (pre suf : List UInt8) (cs : List (Digest × List UInt8))
    (accRev : List (Digest × List UInt8))
    (hLen : ∀ p ∈ cs, p.2.length < 2 ^ 64) :
    wireReadChildren (pre ++ encodeChildren cs ++ suf) cs.length pre.length accRev =
      (accRev.reverse ++ cs, pre.length + (encodeChildren cs).length) := by
  induction cs generalizing pre accRev with
  | nil => simp only [List.length_nil, encodeChildren, wireReadChildren, List.append_nil, Nat.add_zero]
  | cons p tl ih =>
    rcases p with ⟨⟨w0, w1, w2, w3⟩, cb⟩
    simp only [List.length_cons, wireReadChildren, encodeChildren]
    have hcbLt : cb.length < 2 ^ 64 := hLen _ (List.mem_cons_self ..)
    generalize hFull :
      pre ++ (encodeU64LE w0 ++ (encodeU64LE w1 ++ (encodeU64LE w2 ++ (encodeU64LE w3 ++
        (encodeU64LE (BitVec.ofNat 64 cb.length) ++ (pad8 cb ++ encodeChildren tl)))))) ++ suf = full
    have hw0 : full = pre ++ (encodeU64LE w0 ++ (encodeU64LE w1 ++ (encodeU64LE w2 ++
        (encodeU64LE w3 ++ (encodeU64LE (BitVec.ofNat 64 cb.length) ++ (pad8 cb ++ (encodeChildren tl ++ suf))))))) := by
      rw [← hFull]; simp only [List.append_assoc]
    have hd0 : wireU64At full pre.length = w0 := wireU64At_head hw0 rfl
    have hw1 := wire_shift hw0
    have hp1 : (pre ++ encodeU64LE w0).length = pre.length + 8 := by rw [List.length_append, encodeU64LE_length]
    have hd1 : wireU64At full (pre.length + 8) = w1 := wireU64At_head hw1 hp1
    have hw2 := wire_shift hw1
    have hp2 : (pre ++ encodeU64LE w0 ++ encodeU64LE w1).length = pre.length + 16 := by rw [List.length_append, hp1, encodeU64LE_length]
    have hd2 : wireU64At full (pre.length + 16) = w2 := wireU64At_head hw2 hp2
    have hw3 := wire_shift hw2
    have hp3 : (pre ++ encodeU64LE w0 ++ encodeU64LE w1 ++ encodeU64LE w2).length = pre.length + 24 := by rw [List.length_append, hp2, encodeU64LE_length]
    have hd3 : wireU64At full (pre.length + 24) = w3 := wireU64At_head hw3 hp3
    have hw4 := wire_shift hw3
    have hp4 : (pre ++ encodeU64LE w0 ++ encodeU64LE w1 ++ encodeU64LE w2 ++ encodeU64LE w3).length = pre.length + 32 := by rw [List.length_append, hp3, encodeU64LE_length]
    have hcl : (wireU64At full (pre.length + 32)).toNat = cb.length := by
      rw [wireU64At_head hw4 hp4]; simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcbLt]
    have hw5 := wire_shift hw4
    have hp5 : (pre ++ encodeU64LE w0 ++ encodeU64LE w1 ++ encodeU64LE w2 ++ encodeU64LE w3 ++ encodeU64LE (BitVec.ofNat 64 cb.length)).length = pre.length + 40 := by
      rw [List.length_append, hp4, encodeU64LE_length]
    have hbs : wireSliceBytes full (pre.length + 40) cb.length = cb := wireSliceBytes_head hw5 hp5
    have hw6 := wire_shift hw5
    let p6 := pre ++ encodeU64LE w0 ++ encodeU64LE w1 ++ encodeU64LE w2 ++ encodeU64LE w3 ++ encodeU64LE (BitVec.ofNat 64 cb.length) ++ pad8 cb
    have hp6 : p6.length = pre.length + 40 + pad8Len cb.length := by
      unfold p6; rw [List.length_append, hp5, pad8_length]
    have hEq6 : full = p6 ++ encodeChildren tl ++ suf := by
      exact wire_shift hw6
    rw [hd0, hd1, hd2, hd3, hcl, hbs, hEq6, ← hp6,
        ih p6 (((w0, w1, w2, w3), cb) :: accRev) (fun u hu => hLen u (List.mem_cons_of_mem _ hu))]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append, hp6,
      List.length_append, encodeU64LE_length, pad8_length]
    congr 1; omega

private theorem encodeVocabs_len_bound (vs : List (List UInt8)) :
    8 * vs.length ≤ (encodeVocabs vs).length ∧ ∀ v ∈ vs, v.length ≤ (encodeVocabs vs).length := by
  induction vs with
  | nil => simp [encodeVocabs]
  | cons v tl ih =>
    simp only [encodeVocabs, List.length_append, List.length_cons, encodeU64LE_length, pad8_length]
    have hp : v.length ≤ pad8Len v.length := by unfold pad8Len; dsimp only; split <;> omega
    refine ⟨by omega, ?_⟩
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hmem
    · omega
    · have := ih.2 u hmem; omega

private theorem encodeChildren_len_bound (cs : List (Digest × List UInt8)) :
    40 * cs.length ≤ (encodeChildren cs).length ∧ ∀ p ∈ cs, p.2.length ≤ (encodeChildren cs).length := by
  induction cs with
  | nil => simp [encodeChildren]
  | cons p tl ih =>
    rcases p with ⟨d, cb⟩
    simp only [encodeChildren, List.length_append, List.length_cons, encodeU64LE_length, pad8_length]
    have hp : cb.length ≤ pad8Len cb.length := by unfold pad8Len; dsimp only; split <;> omega
    refine ⟨by omega, ?_⟩
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hmem
    · dsimp only; omega
    · have := ih.2 u hmem; omega

private theorem decodeRoundtripWire_of_eq (wire : List UInt8) (inp : RoundtripInput)
    (p1 p2 p3 p4 p5 : Nat)
    (hw0 : (wireU64At wire 0).toNat = inp.srcBytes.length)
    (hw1 : (wireU64At wire 8).toNat = inp.behTlv.length)
    (hw2 : (wireU64At wire 16).toNat = inp.depTlv.length)
    (hw3 : (wireU64At wire 24).toNat = inp.vocabSrcs.length)
    (hw4 : (wireU64At wire 32).toNat = inp.childTlvs.length)
    (hw5 : (wireU64At wire 40).toNat = inp.defaults.length)
    (hp1 : 48 + pad8Len inp.srcBytes.length = p1)
    (hp2 : p1 + pad8Len inp.behTlv.length = p2)
    (hp3 : p2 + pad8Len inp.depTlv.length = p3)
    (hSrc : wireSliceBytes wire 48 inp.srcBytes.length = inp.srcBytes)
    (hBeh : wireSliceBytes wire p1 inp.behTlv.length = inp.behTlv)
    (hDep : wireSliceBytes wire p2 inp.depTlv.length = inp.depTlv)
    (hVoc : wireReadVocabs wire inp.vocabSrcs.length p3 [] = (inp.vocabSrcs, p4))
    (hCh  : wireReadChildren wire inp.childTlvs.length p4 [] = (inp.childTlvs, p5))
    (hDef : wireSliceBytes wire p5 inp.defaults.length = inp.defaults) :
    decodeRoundtripWire wire = inp := by
  unfold decodeRoundtripWire
  rw [hw0, hw1, hw2, hw3, hw4, hw5]
  simp only [decodePayload, hp1, hp2, hp3, hSrc, hBeh, hDep, hVoc]
  simp only [decodeChildren, hCh, hDef]

/-- Exact left-inverse theorem: for every valid `RoundtripInput`, `decodeRoundtripWire`
    recovers `inp` bit-for-bit from `encodeRoundtripInput inp`. -/
theorem decodeRoundtripWire_encode (inp : RoundtripInput) (hValid : inp.valid) :
    decodeRoundtripWire (encodeRoundtripInput inp) = inp := by
  have hCap : (encodeRoundtripInput inp).length ≤ ROUNDTRIP_IN_CAP := hValid
  have hEnc : encodeRoundtripInput inp =
      [] ++ (encodeU64LE (BitVec.ofNat 64 inp.srcBytes.length) ++
      (encodeU64LE (BitVec.ofNat 64 inp.behTlv.length) ++
      (encodeU64LE (BitVec.ofNat 64 inp.depTlv.length) ++
      (encodeU64LE (BitVec.ofNat 64 inp.vocabSrcs.length) ++
      (encodeU64LE (BitVec.ofNat 64 inp.childTlvs.length) ++
      (encodeU64LE (BitVec.ofNat 64 inp.defaults.length) ++
      (pad8 inp.srcBytes ++ (pad8 inp.behTlv ++ (pad8 inp.depTlv ++
      (encodeVocabs inp.vocabSrcs ++ (encodeChildren inp.childTlvs ++ (pad8 inp.defaults ++ [])))))))))))) := by
    unfold encodeRoundtripInput
    rw [foldl_encodeVocabs, foldl_encodeChildren]
    simp only [List.nil_append, List.append_nil, List.append_assoc]
  have hLenTot : (encodeRoundtripInput inp).length =
      48 + pad8Len inp.srcBytes.length + pad8Len inp.behTlv.length + pad8Len inp.depTlv.length +
      (encodeVocabs inp.vocabSrcs).length + (encodeChildren inp.childTlvs).length + pad8Len inp.defaults.length := by
    rw [hEnc]
    simp only [List.length_append, List.length_nil, encodeU64LE_length, pad8_length]; omega
  have hPadGe : ∀ n, n ≤ pad8Len n := fun n => by unfold pad8Len; dsimp only; split <;> omega
  have hVocB := encodeVocabs_len_bound inp.vocabSrcs
  have hChB := encodeChildren_len_bound inp.childTlvs
  have hCap64 : ROUNDTRIP_IN_CAP < 2 ^ 64 := by unfold ROUNDTRIP_IN_CAP; decide
  have hSrcLt : inp.srcBytes.length < 2 ^ 64 := by have := hPadGe inp.srcBytes.length; omega
  have hBehLt : inp.behTlv.length < 2 ^ 64 := by have := hPadGe inp.behTlv.length; omega
  have hDepLt : inp.depTlv.length < 2 ^ 64 := by have := hPadGe inp.depTlv.length; omega
  have hVocLt : inp.vocabSrcs.length < 2 ^ 64 := by omega
  have hChLt  : inp.childTlvs.length < 2 ^ 64 := by omega
  have hDefLt : inp.defaults.length < 2 ^ 64 := by have := hPadGe inp.defaults.length; omega
  generalize hWireDef : encodeRoundtripInput inp = wire
  rw [hWireDef] at hEnc
  -- Step-by-step O(1) prefix shift without expanding chained let-bindings
  have hw0 : (wireU64At wire 0).toNat = inp.srcBytes.length := by
    rw [wireU64At_head (n := 0) hEnc rfl]; simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hSrcLt]
  have he1 := wire_shift hEnc
  let p1 : List UInt8 := ([] : List UInt8) ++ encodeU64LE (BitVec.ofNat 64 inp.srcBytes.length)
  have hl1 : p1.length = 8 := by unfold p1; rw [List.length_append, List.length_nil, encodeU64LE_length]
  have hw1 : (wireU64At wire 8).toNat = inp.behTlv.length := by
    rw [wireU64At_head he1 hl1]; simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hBehLt]
  have he2 := wire_shift he1
  let p2 : List UInt8 := p1 ++ encodeU64LE (BitVec.ofNat 64 inp.behTlv.length)
  have hl2 : p2.length = 16 := by unfold p2; rw [List.length_append, hl1, encodeU64LE_length]
  have hw2 : (wireU64At wire 16).toNat = inp.depTlv.length := by
    rw [wireU64At_head he2 hl2]; simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hDepLt]
  have he3 := wire_shift he2
  let p3 : List UInt8 := p2 ++ encodeU64LE (BitVec.ofNat 64 inp.depTlv.length)
  have hl3 : p3.length = 24 := by unfold p3; rw [List.length_append, hl2, encodeU64LE_length]
  have hw3 : (wireU64At wire 24).toNat = inp.vocabSrcs.length := by
    rw [wireU64At_head he3 hl3]; simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hVocLt]
  have he4 := wire_shift he3
  let p4 : List UInt8 := p3 ++ encodeU64LE (BitVec.ofNat 64 inp.vocabSrcs.length)
  have hl4 : p4.length = 32 := by unfold p4; rw [List.length_append, hl3, encodeU64LE_length]
  have hw4 : (wireU64At wire 32).toNat = inp.childTlvs.length := by
    rw [wireU64At_head he4 hl4]; simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hChLt]
  have he5 := wire_shift he4
  let p5 : List UInt8 := p4 ++ encodeU64LE (BitVec.ofNat 64 inp.childTlvs.length)
  have hl5 : p5.length = 40 := by unfold p5; rw [List.length_append, hl4, encodeU64LE_length]
  have hw5 : (wireU64At wire 40).toNat = inp.defaults.length := by
    rw [wireU64At_head he5 hl5]; simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hDefLt]
  have he6 := wire_shift he5
  let p6 : List UInt8 := p5 ++ encodeU64LE (BitVec.ofNat 64 inp.defaults.length)
  have hl6 : p6.length = 48 := by unfold p6; rw [List.length_append, hl5, encodeU64LE_length]
  have hSrc : wireSliceBytes wire 48 inp.srcBytes.length = inp.srcBytes :=
    wireSliceBytes_head he6 hl6
  have he7 := wire_shift he6
  let s1 : List UInt8 := p6 ++ pad8 inp.srcBytes
  have hs1 : s1.length = 48 + pad8Len inp.srcBytes.length := by unfold s1; rw [List.length_append, hl6, pad8_length]
  have hBeh : wireSliceBytes wire s1.length inp.behTlv.length = inp.behTlv :=
    wireSliceBytes_head he7 rfl
  have he8 := wire_shift he7
  let s2 : List UInt8 := s1 ++ pad8 inp.behTlv
  have hs2 : s2.length = s1.length + pad8Len inp.behTlv.length := by unfold s2; rw [List.length_append, pad8_length]
  have hDep : wireSliceBytes wire s2.length inp.depTlv.length = inp.depTlv :=
    wireSliceBytes_head he8 rfl
  have he9 := wire_shift he8
  let s3 : List UInt8 := s2 ++ pad8 inp.depTlv
  have hs3 : s3.length = s2.length + pad8Len inp.depTlv.length := by unfold s3; rw [List.length_append, pad8_length]
  have he9' : wire = s3 ++ encodeVocabs inp.vocabSrcs ++ (encodeChildren inp.childTlvs ++ (pad8 inp.defaults ++ [])) := by
    exact wire_shift he9
  have he10 := wire_shift he9
  let s4 : List UInt8 := s3 ++ encodeVocabs inp.vocabSrcs
  have hs4 : s4.length = s3.length + (encodeVocabs inp.vocabSrcs).length := List.length_append ..
  have hVoc : wireReadVocabs wire inp.vocabSrcs.length s3.length [] = (inp.vocabSrcs, s4.length) := by
    rw [he9', wireReadVocabs_eq s3 _ inp.vocabSrcs [] (fun v hv => by have := hVocB.2 v hv; omega)]
    simp only [List.reverse_nil, List.nil_append, hs4]
  have he10' : wire = s4 ++ encodeChildren inp.childTlvs ++ (pad8 inp.defaults ++ []) := by
    exact wire_shift he10
  have he11 := wire_shift he10
  let s5 : List UInt8 := s4 ++ encodeChildren inp.childTlvs
  have hs5 : s5.length = s4.length + (encodeChildren inp.childTlvs).length := List.length_append ..
  have hCh : wireReadChildren wire inp.childTlvs.length s4.length [] = (inp.childTlvs, s5.length) := by
    rw [he10', wireReadChildren_eq s4 _ inp.childTlvs [] (fun p hp => by have := hChB.2 p hp; omega)]
    simp only [List.reverse_nil, List.nil_append, hs5]
  have hDef : wireSliceBytes wire s5.length inp.defaults.length = inp.defaults :=
    wireSliceBytes_head he11 rfl
  exact decodeRoundtripWire_of_eq wire inp s1.length s2.length s3.length s4.length s5.length
    hw0 hw1 hw2 hw3 hw4 hw5 hs1.symm hs2.symm hs3.symm hSrc hBeh hDep hVoc hCh hDef

/-- Two distinct valid bundles cannot share a frame, even when they differ only
    in the ordering of children, imported vocabularies, or pinned defaults. -/
theorem encodeRoundtripInput_injective {a b : RoundtripInput} (ha : a.valid) (hb : b.valid)
    (he : encodeRoundtripInput a = encodeRoundtripInput b) : a = b := by
  exact (decodeRoundtripWire_encode a ha).symm.trans
    ((congrArg decodeRoundtripWire he).trans (decodeRoundtripWire_encode b hb))

/-- Lifting from the wire-level checker to the actual RV64IM binary. Bounds are
    per input, not assumptions on the environment or on the outcome of checking. -/
theorem compileWireChecker_sound (prog : FProg)
    (hwf : progWfF prog = true)
    (hmini : MiniImpCompiler.progWf [compiledCoreFStmt prog] 0 = true)
    (hm : prog.mainIdx < prog.fns.length)
    (check : ∀ wire : List UInt8, wire.length ≤ ROUNDTRIP_IN_CAP →
      encodeRoundtripInput (decodeRoundtripWire wire) = wire →
      ∃ b : RCost, EvalTB wire prog [] (prog.fns[prog.mainIdx]'hm).body
          (encBool (WrelaRoundtripBundle (decodeRoundtripWire wire))) b ∧
        b.steps + 2 < rtInitFuel wire.length ∧ b.peakHp ≤ HEAP_BUDGET ∧
        b.peakSp ≤ SP_MAX_WORDS ∧ b.peakCsp + 1 ≤ CSP_MAX_FRAMES) :
    RoundtripBinarySound (compiledCoreFWords prog) (compiledCoreFCostBound prog) := by
  apply coreFVM_sound prog hwf hmini
  intro inp hv
  have hd := decodeRoundtripWire_encode inp hv
  obtain ⟨b, hrun, limits⟩ := check (encodeRoundtripInput inp) hv
    (congrArg encodeRoundtripInput hd)
  rw [hd] at hrun
  exact ⟨hm, b.steps, b.netAlloc, b.peakHp, b.peakSp, b.peakCsp, hrun, limits⟩

end CoreFComb
