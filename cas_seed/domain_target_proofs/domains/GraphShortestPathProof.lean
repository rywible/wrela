/-
  GraphShortestPathProof.lean:
  v4 AC 3 — Exact RV64IM binary & 6-kernel optimality proof for the 4-node, 6-edge
  weighted routing graph (`specs/v4/graph_shortest_path.wrela`), matching
  `WrelaCore.Core.DataAndStreams.HasShortestPath` and `sampleRoutingGraph`.

  Zero `sorry`, zero custom axioms, zero `native_decide` / `bv_decide`, zero floats.
-/
import WrelaCore.Constitution.Bridge
import WrelaCore.Core.DataAndStreams

namespace WrelaDomainTargets.GraphShortestPath

open WrelaCore.Semantics
open WrelaCore.Isa.Rv64
open WrelaCore.Constitution
open WrelaCore.Core.DataAndStreams

/-- Exact 25-word RV64IM binary matching `cas_seed/domain_target_proofs/bins/graph_shortest_path.bin`. -/
def graphShortestPathWords : List InstWord :=
  [ 0x00053283#32, 0x00853303#32, 0x01053383#32, 0x01853e03#32, 0x02053e83#32
  , 0x02853f03#32, 0x007303b3#32, 0x0072bfb3#32, 0x41f00fb3#32, 0x0072c2b3#32
  , 0x01f2f2b3#32, 0x0053c2b3#32, 0x01c282b3#32, 0x01d30333#32, 0x0062bfb3#32
  , 0x41f00fb3#32, 0x0062c2b3#32, 0x01f2f2b3#32, 0x005342b3#32, 0x01e2bfb3#32
  , 0x41f00fb3#32, 0x01e2c2b3#32, 0x01f2f2b3#32, 0x005f4533#32, 0x00008067#32 ]

/-- Parameterized 4-node, 6-edge weighted routing graph matching `sampleRoutingGraph` topology. -/
def routingGraph (w01 w02 w21 w13 w23 w03 : Nat) : FinGraph :=
  { numNodes := 4
    edges :=
      [ { src := 0, dst := 1, weight := w01 }
      , { src := 0, dst := 2, weight := w02 }
      , { src := 2, dst := 1, weight := w21 }
      , { src := 1, dst := 3, weight := w13 }
      , { src := 2, dst := 3, weight := w23 }
      , { src := 0, dst := 3, weight := w03 } ] }

/-- Closed-form optimal 0 ~> 3 shortest-path distance in `routingGraph`. -/
def routingOptDist (w01 w02 w21 w13 w23 w03 : Nat) : Nat :=
  min (min (min w01 (w02 + w21) + w13) (w02 + w23)) w03

/-- Bellman potential function for `routingGraph` from source vertex `0`. -/
def routingPotential (w01 w02 w21 w13 w23 w03 : Nat) : Nat → Nat
  | 0 => 0
  | 1 => min w01 (w02 + w21)
  | 2 => w02
  | _ => routingOptDist w01 w02 w21 w13 w23 w03

theorem routingGraph_sample_eq :
    routingGraph 4 2 1 3 7 9 = sampleRoutingGraph := rfl

/-- General mathematical optimality theorem: for ALL nonnegative edge weights,
    `routingOptDist` is the exact shortest-path distance `0 ~> 3` in `routingGraph`. -/
theorem routingGraph_hasShortestPath (w01 w02 w21 w13 w23 w03 : Nat) :
    HasShortestPath (routingGraph w01 w02 w21 w13 w23 w03) 0 3
      (routingOptDist w01 w02 w21 w13 w23 w03) := by
  let g := routingGraph w01 w02 w21 w13 w23 w03
  let dist := routingPotential w01 w02 w21 w13 w23 w03
  have hrelax : ∀ e ∈ g.edges, dist e.dst ≤ dist e.src + e.weight := by
    intro e he
    simp only [g, routingGraph, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [dist, routingPotential, routingOptDist] <;> omega
  let e01 : WEdge := { src := 0, dst := 1, weight := w01 }
  let e02 : WEdge := { src := 0, dst := 2, weight := w02 }
  let e21 : WEdge := { src := 2, dst := 1, weight := w21 }
  let e13 : WEdge := { src := 1, dst := 3, weight := w13 }
  let e23 : WEdge := { src := 2, dst := 3, weight := w23 }
  let e03 : WEdge := { src := 0, dst := 3, weight := w03 }
  have h0 : 0 < g.numNodes := by simp [g, routingGraph]
  have h1 : 1 < g.numNodes := by simp [g, routingGraph]
  have h2 : 2 < g.numNodes := by simp [g, routingGraph]
  have h3 : 3 < g.numNodes := by simp [g, routingGraph]
  let p03 : GraphPath g 0 3 :=
    GraphPath.cons e03 (by simp [g, routingGraph, e03]) rfl rfl h0 h3
      (GraphPath.nil 3 h3)
  let p023 : GraphPath g 0 3 :=
    GraphPath.cons e02 (by simp [g, routingGraph, e02]) rfl rfl h0 h2
      (GraphPath.cons e23 (by simp [g, routingGraph, e23]) rfl rfl h2 h3
        (GraphPath.nil 3 h3))
  let p013 : GraphPath g 0 3 :=
    GraphPath.cons e01 (by simp [g, routingGraph, e01]) rfl rfl h0 h1
      (GraphPath.cons e13 (by simp [g, routingGraph, e13]) rfl rfl h1 h3
        (GraphPath.nil 3 h3))
  let p0213 : GraphPath g 0 3 :=
    GraphPath.cons e02 (by simp [g, routingGraph, e02]) rfl rfl h0 h2
      (GraphPath.cons e21 (by simp [g, routingGraph, e21]) rfl rfl h2 h1
        (GraphPath.cons e13 (by simp [g, routingGraph, e13]) rfl rfl h1 h3
          (GraphPath.nil 3 h3)))
  have hwit : ∃ wit : GraphPath g 0 3, wit.cost = dist 3 := by
    by_cases h1 : w03 ≤ min (min w01 (w02 + w21) + w13) (w02 + w23)
    · refine ⟨p03, ?_⟩; simp [p03, GraphPath.cost, e03, dist, routingPotential, routingOptDist]; omega
    · by_cases h2 : w02 + w23 ≤ min w01 (w02 + w21) + w13
      · refine ⟨p023, ?_⟩; simp [p023, GraphPath.cost, e02, e23, dist, routingPotential, routingOptDist]; omega
      · by_cases h3 : w01 ≤ w02 + w21
        · refine ⟨p013, ?_⟩; simp [p013, GraphPath.cost, e01, e13, dist, routingPotential, routingOptDist]; omega
        · refine ⟨p0213, ?_⟩; simp [p0213, GraphPath.cost, e02, e21, e13, dist, routingPotential, routingOptDist]; omega
  obtain ⟨wit, hw⟩ := hwit
  exact shortestPath_of_potential dist 0 3 rfl hrelax wit hw

/-! ## Symbolic RV64IM Execution Proofs -/

private theorem fetch_at_code (s : MachineState) (k : Nat) (i : Instr)
    (hc : s.code = loadWords CODE_BASE graphShortestPathWords)
    (hp : s.pc = CODE_BASE + BitVec.ofNat 64 (4 * k))
    (hk : graphShortestPathWords[k]? = some (encode i))
    (hb : 4 * k < 2 ^ 64) :
    s.code s.pc = some (encode i) := by
  rw [hc, hp, loadWords_at CODE_BASE graphShortestPathWords k hb, hk]

private theorem mk_step_reg {s : MachineState} {rd : Reg} {v pc' : Word} {c : CostVec}
    (hrd : rd ≠ .x0) (hstep : step s = some (((s.setReg rd v).setPC pc').addCost c)) :
    ∃ s', step s = some s' ∧ s'.pc = pc' ∧ s'.code = s.code ∧ s'.mem = s.mem ∧
      s'.cost = s.cost + c ∧ (∀ r, s'.getReg r = if r = rd then v else s.getReg r) :=
  ⟨_, hstep, rfl, by simp, by simp, by simp, fun r => by by_cases h : r = rd <;> simp [h, hrd]⟩

private theorem mk_step_pc {s : MachineState} {pc' : Word} {c : CostVec}
    (hstep : step s = some ((s.setPC pc').addCost c)) :
    ∃ s', step s = some s' ∧ s'.pc = pc' ∧ s'.code = s.code ∧ s'.mem = s.mem ∧
      s'.cost = s.cost + c ∧ (∀ r, s'.getReg r = s.getReg r) :=
  ⟨_, hstep, rfl, rfl, rfl, rfl, fun _ => rfl⟩

private theorem bv64_xor_cancel (a b : Word) : b ^^^ (a ^^^ b) = a := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  simp only [BitVec.getElem_xor]
  cases a[i] <;> cases b[i] <;> rfl

private theorem bv64_and_allOnes (a : Word) : a &&& (0#64 - 1#64) = a := by
  have heq : (0#64 - 1#64 : Word) = BitVec.allOnes 64 := rfl
  rw [heq, BitVec.and_allOnes]

private theorem bv64_and_zero (a : Word) : a &&& (0#64 - 0#64) = 0#64 := by
  have hz : (0#64 - 0#64 : Word) = 0#64 := rfl
  rw [hz, BitVec.and_zero]

private theorem bv64_xor_zero (a : Word) : a ^^^ 0#64 = a := BitVec.xor_zero

private theorem branchless_min_bv (a b : Word) :
    b ^^^ ((a ^^^ b) &&& (0#64 - (if BitVec.ult a b then 1#64 else 0#64))) =
      if a.toNat < b.toNat then a else b := by
  by_cases h : a.toNat < b.toNat
  · have hu : BitVec.ult a b = true := by simp [BitVec.ult, h]
    simp only [hu, h, ↓reduceIte, bv64_and_allOnes, bv64_xor_cancel]
  · have hu : BitVec.ult a b = false := by simp [BitVec.ult, h]
    simp only [hu, Bool.false_eq_true, h, ↓reduceIte, bv64_and_zero, bv64_xor_zero]

private theorem bv_ofNat_min (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (if (BitVec.ofNat 64 a).toNat < (BitVec.ofNat 64 b).toNat
     then BitVec.ofNat 64 a else BitVec.ofNat 64 b) = BitVec.ofNat 64 (min a b) := by
  have ha' : (BitVec.ofNat 64 a).toNat = a := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt ha
  have hb' : (BitVec.ofNat 64 b).toNat = b := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hb
  rw [ha', hb']
  by_cases h : a < b
  · simp [h, Nat.min_def, Nat.le_of_lt h]
  · have hle : b ≤ a := by omega
    by_cases heq : a = b
    · subst heq; simp
    · have hnot : ¬ a ≤ b := by omega
      simp [h, Nat.min_def, hnot]

private theorem bv_ofNat_add (a b : Nat) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_ofNat]

private theorem pc_next (k : Nat) (hk : 4 * (k + 1) < 2 ^ 64) :
    (CODE_BASE + BitVec.ofNat 64 (4 * k)) + 4#64 = CODE_BASE + BitVec.ofNat 64 (4 * (k + 1)) := by
  rw [BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- Reusable 5-instruction branchless-min block:
    `SLTU x31, ra, rb; SUB x31, x0, x31; XOR ra, ra, rb; AND ra, ra, x31; XOR rd, rb, ra`. -/
private theorem step_branchless_min (s : MachineState) (k : Nat) (ra rb rd : Reg)
    (hra : ra ≠ .x0) (hrd : rd ≠ .x0) (hneq31 : ra ≠ .x31) (hrb31 : rb ≠ .x31) (hrab : ra ≠ rb)
    (hc : s.code = loadWords CODE_BASE graphShortestPathWords)
    (hp : s.pc = CODE_BASE + BitVec.ofNat 64 (4 * k))
    (hk0 : graphShortestPathWords[k]? = some (encode (.SLTU .x31 ra rb)))
    (hk1 : graphShortestPathWords[k + 1]? = some (encode (.SUB .x31 .x0 .x31)))
    (hk2 : graphShortestPathWords[k + 2]? = some (encode (.XOR ra ra rb)))
    (hk3 : graphShortestPathWords[k + 3]? = some (encode (.AND ra ra .x31)))
    (hk4 : graphShortestPathWords[k + 4]? = some (encode (.XOR rd rb ra)))
    (hb : 4 * (k + 5) < 2 ^ 64) :
    ∃ s', stepN 5 s = some s' ∧
      s'.pc = CODE_BASE + BitVec.ofNat 64 (4 * (k + 5)) ∧
      s'.code = s.code ∧ s'.mem = s.mem ∧
      s'.cost = s.cost + { alu := 5 } ∧
      s'.getReg rd = (if (s.getReg ra).toNat < (s.getReg rb).toNat then s.getReg ra else s.getReg rb) ∧
      (∀ r, r ≠ .x31 → r ≠ ra → r ≠ rd → s'.getReg r = s.getReg r) := by
  obtain ⟨s1, hs1, hp1', hc1, hm1, hco1, hr1⟩ :=
    mk_step_reg (by decide) (step_SLTU s .x31 ra rb (fetch_at_code s k _ hc hp hk0 (by omega)))
  have hp1 : s1.pc = CODE_BASE + BitVec.ofNat 64 (4 * (k + 1)) := by rw [hp1', hp, pc_next k (by omega)]
  obtain ⟨s2, hs2, hp2', hc2, hm2, hco2, hr2⟩ :=
    mk_step_reg (by decide) (step_SUB s1 .x31 .x0 .x31 (fetch_at_code s1 (k + 1) _ (hc1.trans hc) hp1 hk1 (by omega)))
  have hp2 : s2.pc = CODE_BASE + BitVec.ofNat 64 (4 * (k + 2)) := by rw [hp2', hp1, pc_next (k + 1) (by omega)]
  obtain ⟨s3, hs3, hp3', hc3, hm3, hco3, hr3⟩ :=
    mk_step_reg hra (step_XOR s2 ra ra rb (fetch_at_code s2 (k + 2) _ (hc2.trans (hc1.trans hc)) hp2 hk2 (by omega)))
  have hp3 : s3.pc = CODE_BASE + BitVec.ofNat 64 (4 * (k + 3)) := by rw [hp3', hp2, pc_next (k + 2) (by omega)]
  obtain ⟨s4, hs4, hp4', hc4, hm4, hco4, hr4⟩ :=
    mk_step_reg hra (step_AND s3 ra ra .x31 (fetch_at_code s3 (k + 3) _ (hc3.trans (hc2.trans (hc1.trans hc))) hp3 hk3 (by omega)))
  have hp4 : s4.pc = CODE_BASE + BitVec.ofNat 64 (4 * (k + 4)) := by rw [hp4', hp3, pc_next (k + 3) (by omega)]
  obtain ⟨s5, hs5, hp5', hc5, hm5, hco5, hr5⟩ :=
    mk_step_reg hrd (step_XOR s4 rd rb ra (fetch_at_code s4 (k + 4) _ (hc4.trans (hc3.trans (hc2.trans (hc1.trans hc)))) hp4 hk4 (by omega)))
  have hp5 : s5.pc = CODE_BASE + BitVec.ofNat 64 (4 * (k + 5)) := by rw [hp5', hp4, pc_next (k + 4) (by omega)]
  have hrun : stepN 5 s = some s5 := by
    rw [stepN_cons 4 s s1 hs1, stepN_cons 3 s1 s2 hs2, stepN_cons 2 s2 s3 hs3,
        stepN_cons 1 s3 s4 hs4, stepN_cons 0 s4 s5 hs5, stepN_zero]
  have hcost : s5.cost = s.cost + { alu := 5 } := by
    rw [hco5, hco4, hco3, hco2, hco1]
    cases s.cost; rfl
  have hrb_s4 : s4.getReg rb = s.getReg rb := by
    rw [hr4, if_neg (Ne.symm hrab), hr3, if_neg (Ne.symm hrab),
        hr2, if_neg hrb31, hr1, if_neg hrb31]
  have hra_s2 : s2.getReg ra = s.getReg ra := by
    rw [hr2, if_neg hneq31, hr1, if_neg hneq31]
  have hrb_s2 : s2.getReg rb = s.getReg rb := by
    rw [hr2, if_neg hrb31, hr1, if_neg hrb31]
  have hx31_s3 : s3.getReg .x31 = 0#64 - (if BitVec.ult (s.getReg ra) (s.getReg rb) then 1#64 else 0#64) := by
    rw [hr3, if_neg (Ne.symm hneq31), hr2, if_pos rfl, MachineState.getReg_x0, hr1, if_pos rfl]
  have hra_s4 : s4.getReg ra =
      (s.getReg ra ^^^ s.getReg rb) &&&
        (0#64 - (if BitVec.ult (s.getReg ra) (s.getReg rb) then 1#64 else 0#64)) := by
    rw [hr4, if_pos rfl, hr3, if_pos rfl, hra_s2, hrb_s2, hx31_s3]
  have hrd_val : s5.getReg rd =
      if (s.getReg ra).toNat < (s.getReg rb).toNat then s.getReg ra else s.getReg rb := by
    rw [hr5, if_pos rfl, hrb_s4, hra_s4]
    exact branchless_min_bv (s.getReg ra) (s.getReg rb)
  refine ⟨s5, hrun, hp5, hc5.trans (hc4.trans (hc3.trans (hc2.trans hc1))),
          hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))), hcost, hrd_val, ?_⟩
  intro r hr31 hrra hrrd
  rw [hr5, if_neg hrrd, hr4, if_neg hrra, hr3, if_neg hrra, hr2, if_neg hr31, hr1, if_neg hr31]

/-- Exact symbolic RV64IM execution of `graphShortestPathWords` on ANY 6 weights `< 2^60`. -/
theorem graph_shortest_path_rv64_exact (w01 w02 w21 w13 w23 w03 : Nat)
    (h01 : w01 < 2 ^ 60) (h02 : w02 < 2 ^ 60) (h21 : w21 < 2 ^ 60)
    (h13 : w13 < 2 ^ 60) (h23 : w23 < 2 ^ 60) (h03 : w03 < 2 ^ 60) :
    let ws : List Word :=
      [ BitVec.ofNat 64 w01, BitVec.ofNat 64 w02, BitVec.ofNat 64 w21
      , BitVec.ofNat 64 w13, BitVec.ofNat 64 w23, BitVec.ofNat 64 w03 ]
    ∃ s',
      stepN 25 (initPureState graphShortestPathWords { arrays := [ws], scalars := [] }) = some s' ∧
      s'.pc = HALT_ADDR ∧
      s'.cost = { alu := 18, mem := 6, branch := 1, mulDiv := 0 } ∧
      s'.getReg .x10 = BitVec.ofNat 64 (routingOptDist w01 w02 w21 w13 w23 w03) ∧
      (s'.getReg .x10).toNat = routingOptDist w01 w02 w21 w13 w23 w03 := by
  intro ws
  let s0 := initPureState graphShortestPathWords { arrays := [ws], scalars := [] }
  have hmem0 : s0.mem = initMemWords IN_BASE ws := by simp [s0]
  have hcode0 : s0.code = loadWords CODE_BASE graphShortestPathWords := rfl
  have hx10_0 : s0.getReg .x10 = IN_BASE := rfl
  have hx1_0 : s0.getReg .x1 = HALT_ADDR := rfl
  -- Helper for reading the 6 input weights
  have hld0 : readDword s0.mem (IN_BASE + BitVec.signExtend 64 0#12) = BitVec.ofNat 64 w01 := by
    rw [hmem0]; exact readDword_initPureMem ws 0 (by simp [ws]) (by simp [ws, MAX_ARRAY_LEN])
  have hld1 : readDword s0.mem (IN_BASE + BitVec.signExtend 64 8#12) = BitVec.ofNat 64 w02 := by
    rw [hmem0]; exact readDword_initPureMem ws 1 (by simp [ws]) (by simp [ws, MAX_ARRAY_LEN])
  have hld2 : readDword s0.mem (IN_BASE + BitVec.signExtend 64 16#12) = BitVec.ofNat 64 w21 := by
    rw [hmem0]; exact readDword_initPureMem ws 2 (by simp [ws]) (by simp [ws, MAX_ARRAY_LEN])
  have hld3 : readDword s0.mem (IN_BASE + BitVec.signExtend 64 24#12) = BitVec.ofNat 64 w13 := by
    rw [hmem0]; exact readDword_initPureMem ws 3 (by simp [ws]) (by simp [ws, MAX_ARRAY_LEN])
  have hld4 : readDword s0.mem (IN_BASE + BitVec.signExtend 64 32#12) = BitVec.ofNat 64 w23 := by
    rw [hmem0]; exact readDword_initPureMem ws 4 (by simp [ws]) (by simp [ws, MAX_ARRAY_LEN])
  have hld5 : readDword s0.mem (IN_BASE + BitVec.signExtend 64 40#12) = BitVec.ofNat 64 w03 := by
    rw [hmem0]; exact readDword_initPureMem ws 5 (by simp [ws]) (by simp [ws, MAX_ARRAY_LEN])
  -- Steps 0..5: 6 LD instructions
  obtain ⟨s1, hs1, hp1', hc1, hm1, hco1, hr1⟩ :=
    mk_step_reg (by decide) (step_LD s0 .x5 .x10 0#12
      (fetch_at_code s0 0 _ hcode0 (by simp [s0]) rfl (by decide)) (by rw [hx10_0]; exact inBase_valid_dword 0 (by decide)))
  have hp1 : s1.pc = CODE_BASE + BitVec.ofNat 64 (4 * 1) := by rw [hp1']; rfl
  obtain ⟨s2, hs2, hp2', hc2, hm2, hco2, hr2⟩ :=
    mk_step_reg (by decide) (step_LD s1 .x6 .x10 8#12
      (fetch_at_code s1 1 _ (hc1.trans hcode0) hp1 rfl (by decide)) (by rw [hr1]; simp [hx10_0]; exact inBase_valid_dword 1 (by decide)))
  have hp2 : s2.pc = CODE_BASE + BitVec.ofNat 64 (4 * 2) := by rw [hp2', hp1]; rfl
  obtain ⟨s3, hs3, hp3', hc3, hm3, hco3, hr3⟩ :=
    mk_step_reg (by decide) (step_LD s2 .x7 .x10 16#12
      (fetch_at_code s2 2 _ (hc2.trans (hc1.trans hcode0)) hp2 rfl (by decide)) (by rw [hr2, hr1]; simp [hx10_0]; exact inBase_valid_dword 2 (by decide)))
  have hp3 : s3.pc = CODE_BASE + BitVec.ofNat 64 (4 * 3) := by rw [hp3', hp2]; rfl
  obtain ⟨s4, hs4, hp4', hc4, hm4, hco4, hr4⟩ :=
    mk_step_reg (by decide) (step_LD s3 .x28 .x10 24#12
      (fetch_at_code s3 3 _ (hc3.trans (hc2.trans (hc1.trans hcode0))) hp3 rfl (by decide)) (by rw [hr3, hr2, hr1]; simp [hx10_0]; exact inBase_valid_dword 3 (by decide)))
  have hp4 : s4.pc = CODE_BASE + BitVec.ofNat 64 (4 * 4) := by rw [hp4', hp3]; rfl
  obtain ⟨s5, hs5, hp5', hc5, hm5, hco5, hr5⟩ :=
    mk_step_reg (by decide) (step_LD s4 .x29 .x10 32#12
      (fetch_at_code s4 4 _ (hc4.trans (hc3.trans (hc2.trans (hc1.trans hcode0)))) hp4 rfl (by decide)) (by rw [hr4, hr3, hr2, hr1]; simp [hx10_0]; exact inBase_valid_dword 4 (by decide)))
  have hp5 : s5.pc = CODE_BASE + BitVec.ofNat 64 (4 * 5) := by rw [hp5', hp4]; rfl
  obtain ⟨s6, hs6, hp6', hc6, hm6, hco6, hr6⟩ :=
    mk_step_reg (by decide) (step_LD s5 .x30 .x10 40#12
      (fetch_at_code s5 5 _ (hc5.trans (hc4.trans (hc3.trans (hc2.trans (hc1.trans hcode0))))) hp5 rfl (by decide)) (by rw [hr5, hr4, hr3, hr2, hr1]; simp [hx10_0]; exact inBase_valid_dword 5 (by decide)))
  have hp6 : s6.pc = CODE_BASE + BitVec.ofNat 64 (4 * 6) := by rw [hp6', hp5]; rfl
  have hcode6 : s6.code = loadWords CODE_BASE graphShortestPathWords :=
    hc6.trans (hc5.trans (hc4.trans (hc3.trans (hc2.trans (hc1.trans hcode0)))))
  have hr6_x1 : s6.getReg .x1 = HALT_ADDR := by
    rw [hr6, if_neg (by decide), hr5, if_neg (by decide), hr4, if_neg (by decide),
        hr3, if_neg (by decide), hr2, if_neg (by decide), hr1, if_neg (by decide), hx1_0]
  have hr6_x5 : s6.getReg .x5 = BitVec.ofNat 64 w01 := by
    rw [hr6, if_neg (by decide), hr5, if_neg (by decide), hr4, if_neg (by decide),
        hr3, if_neg (by decide), hr2, if_neg (by decide), hr1, if_pos rfl, hx10_0, hld0]
  have hr6_x6 : s6.getReg .x6 = BitVec.ofNat 64 w02 := by
    rw [hr6, if_neg (by decide), hr5, if_neg (by decide), hr4, if_neg (by decide),
        hr3, if_neg (by decide), hr2, if_pos rfl, hr1, if_neg (by decide), hm1, hx10_0, hld1]
  have hr6_x7 : s6.getReg .x7 = BitVec.ofNat 64 w21 := by
    rw [hr6, if_neg (by decide), hr5, if_neg (by decide), hr4, if_neg (by decide),
        hr3, if_pos rfl, hr2, if_neg (by decide), hr1, if_neg (by decide), hm2, hm1, hx10_0, hld2]
  have hr6_x28 : s6.getReg .x28 = BitVec.ofNat 64 w13 := by
    rw [hr6, if_neg (by decide), hr5, if_neg (by decide), hr4, if_pos rfl,
        hr3, if_neg (by decide), hr2, if_neg (by decide), hr1, if_neg (by decide), hm3, hm2, hm1, hx10_0, hld3]
  have hr6_x29 : s6.getReg .x29 = BitVec.ofNat 64 w23 := by
    rw [hr6, if_neg (by decide), hr5, if_pos rfl, hr4, if_neg (by decide),
        hr3, if_neg (by decide), hr2, if_neg (by decide), hr1, if_neg (by decide), hm4, hm3, hm2, hm1, hx10_0, hld4]
  have hr6_x30 : s6.getReg .x30 = BitVec.ofNat 64 w03 := by
    rw [hr6, if_pos rfl, hr5, if_neg (by decide), hr4, if_neg (by decide),
        hr3, if_neg (by decide), hr2, if_neg (by decide), hr1, if_neg (by decide), hm5, hm4, hm3, hm2, hm1, hx10_0, hld5]
  -- Step 6: ADD x7, x6, x7 -> w02 + w21
  obtain ⟨s7, hs7, hp7', hc7, hm7, hco7, hr7⟩ :=
    mk_step_reg (by decide) (step_ADD s6 .x7 .x6 .x7 (fetch_at_code s6 6 _ hcode6 hp6 rfl (by decide)))
  have hp7 : s7.pc = CODE_BASE + BitVec.ofNat 64 (4 * 7) := by rw [hp7', hp6]; rfl
  have hcode7 : s7.code = loadWords CODE_BASE graphShortestPathWords := hc7.trans hcode6
  have hr7_x5 : s7.getReg .x5 = BitVec.ofNat 64 w01 := by simp [hr7, hr6_x5]
  have hr7_x7 : s7.getReg .x7 = BitVec.ofNat 64 (w02 + w21) := by
    rw [hr7, if_pos rfl, hr6_x6, hr6_x7, bv_ofNat_add]
  -- Steps 7..11: branchless min(x5, x7) -> x5 = d1 = min(w01, w02 + w21)
  obtain ⟨s12, hs12, hp12, hc12, _, hco12, hx5_12, hpres12⟩ :=
    step_branchless_min s7 7 .x5 .x7 .x5 (by decide) (by decide) (by decide) (by decide) (by decide)
      hcode7 hp7 rfl rfl rfl rfl rfl (by decide)
  have hd1 : s12.getReg .x5 = BitVec.ofNat 64 (min w01 (w02 + w21)) := by
    rw [hx5_12, hr7_x5, hr7_x7]
    exact bv_ofNat_min w01 (w02 + w21) (by omega) (by omega)
  have hr12_x1 : s12.getReg .x1 = HALT_ADDR := by rw [hpres12 .x1 (by decide) (by decide) (by decide), hr7]; simp [hr6_x1]
  have hr12_x6 : s12.getReg .x6 = BitVec.ofNat 64 w02 := by rw [hpres12 .x6 (by decide) (by decide) (by decide), hr7]; simp [hr6_x6]
  have hr12_x28 : s12.getReg .x28 = BitVec.ofNat 64 w13 := by rw [hpres12 .x28 (by decide) (by decide) (by decide), hr7]; simp [hr6_x28]
  have hr12_x29 : s12.getReg .x29 = BitVec.ofNat 64 w23 := by rw [hpres12 .x29 (by decide) (by decide) (by decide), hr7]; simp [hr6_x29]
  have hr12_x30 : s12.getReg .x30 = BitVec.ofNat 64 w03 := by rw [hpres12 .x30 (by decide) (by decide) (by decide), hr7]; simp [hr6_x30]
  -- Step 12: ADD x5, x5, x28 -> d1 + w13
  obtain ⟨s13, hs13, hp13', hc13, _, hco13, hr13⟩ :=
    mk_step_reg (by decide) (step_ADD s12 .x5 .x5 .x28 (fetch_at_code s12 12 _ (hc12.trans hcode7) hp12 rfl (by decide)))
  have hp13 : s13.pc = CODE_BASE + BitVec.ofNat 64 (4 * 13) := by rw [hp13', hp12]; rfl
  -- Step 13: ADD x6, x6, x29 -> w02 + w23
  obtain ⟨s14, hs14, hp14', hc14, _, hco14, hr14⟩ :=
    mk_step_reg (by decide) (step_ADD s13 .x6 .x6 .x29 (fetch_at_code s13 13 _ (hc13.trans (hc12.trans hcode7)) hp13 rfl (by decide)))
  have hp14 : s14.pc = CODE_BASE + BitVec.ofNat 64 (4 * 14) := by rw [hp14', hp13]; rfl
  have hcode14 : s14.code = loadWords CODE_BASE graphShortestPathWords := hc14.trans (hc13.trans (hc12.trans hcode7))
  have hr14_x5 : s14.getReg .x5 = BitVec.ofNat 64 (min w01 (w02 + w21) + w13) := by
    rw [hr14, if_neg (by decide), hr13, if_pos rfl, hd1, hr12_x28, bv_ofNat_add]
  have hr14_x6 : s14.getReg .x6 = BitVec.ofNat 64 (w02 + w23) := by
    rw [hr14, if_pos rfl, hr13, if_neg (by decide), hr13, if_neg (by decide), hr12_x6, hr12_x29, bv_ofNat_add]
  -- Steps 14..18: branchless min(x5, x6) -> x5 = c12 = min(d1 + w13, w02 + w23)
  obtain ⟨s19, hs19, hp19, hc19, _, hco19, hx5_19, hpres19⟩ :=
    step_branchless_min s14 14 .x5 .x6 .x5 (by decide) (by decide) (by decide) (by decide) (by decide)
      hcode14 hp14 rfl rfl rfl rfl rfl (by decide)
  have hc12Val : s19.getReg .x5 = BitVec.ofNat 64 (min (min w01 (w02 + w21) + w13) (w02 + w23)) := by
    rw [hx5_19, hr14_x5, hr14_x6]
    exact bv_ofNat_min _ _ (by omega) (by omega)
  have hr19_x1 : s19.getReg .x1 = HALT_ADDR := by
    rw [hpres19 .x1 (by decide) (by decide) (by decide), hr14, if_neg (by decide), hr13, if_neg (by decide), hr12_x1]
  have hr19_x30 : s19.getReg .x30 = BitVec.ofNat 64 w03 := by
    rw [hpres19 .x30 (by decide) (by decide) (by decide), hr14, if_neg (by decide), hr13, if_neg (by decide), hr12_x30]
  -- Steps 19..23: branchless min(x5, x30) -> x10 = d3 = routingOptDist
  obtain ⟨s24, hs24, hp24, hc24, _, hco24, hx10_24, hpres24⟩ :=
    step_branchless_min s19 19 .x5 .x30 .x10 (by decide) (by decide) (by decide) (by decide) (by decide)
      (hc19.trans hcode14) hp19 rfl rfl rfl rfl rfl (by decide)
  have hd3Val : s24.getReg .x10 = BitVec.ofNat 64 (routingOptDist w01 w02 w21 w13 w23 w03) := by
    rw [hx10_24, hc12Val, hr19_x30]
    exact bv_ofNat_min _ _ (by omega) (by omega)
  have hr24_x1 : s24.getReg .x1 = HALT_ADDR := by
    rw [hpres24 .x1 (by decide) (by decide) (by decide), hr19_x1]
  -- Step 24: JALR x0, x1, 0 -> HALT_ADDR
  have hjalr := step_JALR s24 .x0 .x1 0#12
    (fetch_at_code s24 24 _ (hc24.trans (hc19.trans hcode14)) hp24 rfl (by decide))
    (by rw [hr24_x1]; rfl)
  simp only [MachineState.setReg_x0] at hjalr
  obtain ⟨s25, hs25, hp25', _, _, hco25, hr25⟩ := mk_step_pc hjalr
  -- Stitch all 25 steps cleanly
  have h0_7 : stepN 7 s0 = some s7 := by
    rw [stepN_cons 6 s0 s1 hs1, stepN_cons 5 s1 s2 hs2, stepN_cons 4 s2 s3 hs3,
        stepN_cons 3 s3 s4 hs4, stepN_cons 2 s4 s5 hs5, stepN_cons 1 s5 s6 hs6,
        stepN_cons 0 s6 s7 hs7, stepN_zero]
  have h12_14 : stepN 2 s12 = some s14 := by
    rw [stepN_cons 1 s12 s13 hs13, stepN_cons 0 s13 s14 hs14, stepN_zero]
  have h24_25 : stepN 1 s24 = some s25 := by rw [stepN_one]; exact hs25
  have htotal : stepN 25 s0 = some s25 :=
    stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans h0_7 hs12) h12_14) hs19) hs24) h24_25
  have hx10_final : s25.getReg .x10 = BitVec.ofNat 64 (routingOptDist w01 w02 w21 w13 w23 w03) := by
    rw [hr25, hd3Val]
  have hoptLt : routingOptDist w01 w02 w21 w13 w23 w03 < 2 ^ 64 := by
    unfold routingOptDist; omega
  have htoNat : (s25.getReg .x10).toNat = routingOptDist w01 w02 w21 w13 w23 w03 := by
    rw [hx10_final, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hoptLt]
  have hcostFinal : s25.cost = { alu := 18, mem := 6, branch := 1, mulDiv := 0 } := by
    rw [hco25, hco24, hco19, hco14, hco13, hco12, hco7, hco6, hco5, hco4, hco3, hco2, hco1]
    rfl
  exact ⟨s25, htotal, by rw [hp25', hr24_x1]; rfl, hcostFinal, hx10_final, htoNat⟩

/-- End-to-end RV64IM binary optimality theorem: for ALL edge weights `< 2^60`,
    `graphShortestPathWords` halts at `HALT_ADDR` in 25 steps and its return value `x10`
    satisfies `WrelaCore.Core.DataAndStreams.HasShortestPath (routingGraph ...) 0 3 (s'.getReg .x10).toNat`! -/
theorem graph_shortest_path_rv64_optimal (w01 w02 w21 w13 w23 w03 : Nat)
    (h01 : w01 < 2 ^ 60) (h02 : w02 < 2 ^ 60) (h21 : w21 < 2 ^ 60)
    (h13 : w13 < 2 ^ 60) (h23 : w23 < 2 ^ 60) (h03 : w03 < 2 ^ 60) :
    let ws : List Word :=
      [ BitVec.ofNat 64 w01, BitVec.ofNat 64 w02, BitVec.ofNat 64 w21
      , BitVec.ofNat 64 w13, BitVec.ofNat 64 w23, BitVec.ofNat 64 w03 ]
    ∃ s',
      stepN 25 (initPureState graphShortestPathWords { arrays := [ws], scalars := [] }) = some s' ∧
      s'.pc = HALT_ADDR ∧
      HasShortestPath (routingGraph w01 w02 w21 w13 w23 w03) 0 3 (s'.getReg .x10).toNat := by
  intro ws
  obtain ⟨s', hrun, hpc, _, _, hnat⟩ :=
    graph_shortest_path_rv64_exact w01 w02 w21 w13 w23 w03 h01 h02 h21 h13 h23 h03
  refine ⟨s', hrun, hpc, ?_⟩
  rw [hnat]
  exact routingGraph_hasShortestPath w01 w02 w21 w13 w23 w03

/-- Concrete instantiation on `sampleRoutingGraph` (`[4, 2, 1, 3, 7, 9] -> 6`),
    matching `WrelaCore.Core.DataAndStreams.shortestPath_optimal`. -/
theorem graph_shortest_path_sample_optimal :
    let ws : List Word := [4#64, 2#64, 1#64, 3#64, 7#64, 9#64]
    ∃ s',
      stepN 25 (initPureState graphShortestPathWords { arrays := [ws], scalars := [] }) = some s' ∧
      s'.pc = HALT_ADDR ∧
      s'.getReg .x10 = 6#64 ∧
      HasShortestPath sampleRoutingGraph 0 3 (s'.getReg .x10).toNat := by
  obtain ⟨s', hrun, hpc, _, hx10, hnat⟩ :=
    graph_shortest_path_rv64_exact 4 2 1 3 7 9
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  refine ⟨s', hrun, hpc, hx10, ?_⟩
  rw [hnat]
  exact shortestPath_optimal

end WrelaDomainTargets.GraphShortestPath
