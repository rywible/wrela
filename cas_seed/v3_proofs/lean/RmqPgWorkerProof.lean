/-
  RmqPgWorkerProof: 6-kernel-verified RV64IM proof for `specs/v3/rmq_pg_worker.wrela`.

  Proves that the real 40-instruction RV64IM binary `V3BinWords.rmqPgWorkerWords`:
  1. Binds explicitly to `[ASSUMED]` `Wrela.Core.RelationsAndOwnership.ExternContract` ports
     for RabbitMQ (`atLeastOnce`, `mayDuplicate`, `mayTimeout`) and Postgres (`mayTimeout`).
  2. Executes total, bounded (`≤ 512` steps, `≤ 4` effects) transitions over every state
     `[processedIds, committedCount]` and every `(cmd, msgId, payload, deliveryTag)`:
     - Fresh valid delivery (`cmd = 0, msgId < 64, tag ≠ 0, bit = 0`): sets bit `msgId`,
       increments `committedCount`, emits `[PG_COMMIT, RMQ_ACK]` (strict commit-before-ACK!),
       returns `status = 0, reply = 1, numEffects = 2`.
     - Duplicate delivery (`cmd = 0, msgId < 64, tag ≠ 0, bit = 1`): leaves state verbatim,
       emits ZERO effects (`numEffects = 0`), returns `status = 0, reply = 0`.
     - Invalid / rejected call: atomic rollback (state unchanged), ZERO effects,
       returns `status = 1, reply = 0`.
  3. Across ANY arbitrary trace of deliveries, duplicates, and rejected calls executed on the
     real RV64IM binary, guarantees ZERO duplicate `PG_COMMIT` writes (`Nodup`) and STRICT
     commit-before-ACK ordering across the entire cumulative RV64IM effect log, alongside
     `Wrela.Core.RelationsAndOwnership.rmq_pg_worker_no_double_write`.

  ZERO `sorry`, ZERO custom axioms, ZERO `native_decide`/`bv_decide`, ZERO floats.
-/
import Wrela.Isa.Rv64
import Wrela.Semantics
import Wrela.Constitution.Bridge
import Wrela.Core.RelationsAndOwnership
import V3BinWords
import V3Common

namespace V3Proofs.RmqPgWorker

open Wrela.Isa.Rv64
open Wrela.Semantics
open Wrela.Constitution
open Wrela.Core.RelationsAndOwnership
open V3BinWords
open V3Common

/-- Canonical effect tags emitted by `rmq_pg_worker.bin`. -/
def TAG_PG_COMMIT : Word := 1#64
def TAG_RMQ_ACK   : Word := 2#64

/-- `[ASSUMED]` Postgres external port contract matching `specs/v3/vocab_postgres.wrela`. -/
def pgExternContract : ExternContract DeliveryEvent :=
  { serviceName  := "Postgres"
    badge        := .assumed
    atLeastOnce  := false
    atMostOnce   := true
    mayDuplicate := false
    mayTimeout   := true
    assumePred   := fun _ => True }

/-- Both external service contracts carry the mandatory `[ASSUMED]` audit badge. -/
theorem rmqPgWorker_extern_assumed :
    rmqExternContract.isAssumed ∧ pgExternContract.isAssumed :=
  ⟨rmqExternContract_assumed, rfl⟩

/-- Bit-membership check on the 64-bit `processed_ids` bitset. -/
def bitIsSet (bitset : Word) (msgId : Word) : Bool :=
  (bitset &&& (1#64 <<< (msgId.toNat % 64))) != 0#64

/-- Effect record emitted for Postgres commit (Effect slot 0). -/
def pgCommitEffect (tag msgId payload : Word) : EffectRecord :=
  { tag := TAG_PG_COMMIT, arg0 := tag, arg1 := msgId, arg2 := payload }

/-- Effect record emitted for RabbitMQ ACK (Effect slot 1). -/
def rmqAckEffect (tag msgId : Word) : EffectRecord :=
  { tag := TAG_RMQ_ACK, arg0 := tag, arg1 := msgId, arg2 := 0#64 }

/-- Expected transition outcome of `rmq_pg_worker.bin` on state `[bitset, count]`. -/
def rmqPgExpected (bitset count cmd msgId payload tag : Word) : MachineOutput :=
  if cmd != 0#64 || !(BitVec.ult msgId 64#64) || tag == 0#64 then
    { status := 1#64, reply := 0#64, postState := [bitset, count], effects := [] }
  else
    let mask := 1#64 <<< (msgId.toNat % 64)
    if (bitset &&& mask) != 0#64 then
      { status := 0#64, reply := 0#64, postState := [bitset, count], effects := [] }
    else
      { status    := 0#64
        reply     := 1#64
        postState := [bitset ||| mask, count + 1#64]
        effects   := [pgCommitEffect tag msgId payload, rmqAckEffect tag msgId] }

private theorem effectBase_add_toNat (off : Nat) (hoff : off < 0x8000) :
    (EFFECT_BASE + BitVec.ofNat 64 off).toNat = EFFECT_BASE.toNat + off := by
  have hb : EFFECT_BASE.toNat = 0x40006000 := rfl
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem out_effect_disjoint (k1 k2 : Nat) (h1 : k1 < 16) (h2 : k2 < 16) :
    OUT_BASE.toNat + 8 * (k1 + 1) ≤ EFFECT_BASE.toNat + 8 * k2 ∨
    EFFECT_BASE.toNat + 8 * (k2 + 1) ≤ OUT_BASE.toNat + 8 * k1 := by
  have ha : OUT_BASE.toNat = 0x40004000 := rfl
  have hb : EFFECT_BASE.toNat = 0x40006000 := rfl
  omega

private theorem readOutWords_two (m : Word → BitVec 8) :
    readOutWords m 2 = [readDword m OUT_BASE, readDword m (OUT_BASE + 8#64)] := by
  unfold readOutWords readOutWordsAt
  simp [List.range_succ]

private theorem readEffects_zero (m : Word → BitVec 8) :
    readEffects m 0 = [] := rfl

private theorem readEffects_two (m : Word → BitVec 8) :
    readEffects m 2 =
      [{ tag  := readDword m EFFECT_BASE
         arg0 := readDword m (EFFECT_BASE + 8#64)
         arg1 := readDword m (EFFECT_BASE + 16#64)
         arg2 := readDword m (EFFECT_BASE + 24#64) },
       { tag  := readDword m (EFFECT_BASE + 32#64)
         arg0 := readDword m (EFFECT_BASE + 40#64)
         arg1 := readDword m (EFFECT_BASE + 48#64)
         arg2 := readDword m (EFFECT_BASE + 56#64) }] := by
  unfold readEffects readEffectsAt readEffectAt
  simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons,
             List.map_nil, List.singleton_append]
  have e0 : EFFECT_BASE + BitVec.ofNat 64 (32 * 0) = EFFECT_BASE := by decide
  have e4 : EFFECT_BASE + BitVec.ofNat 64 (32 * 1) = EFFECT_BASE + 32#64 := by decide
  have a1 : (EFFECT_BASE + 32#64) + 8#64 = EFFECT_BASE + 40#64 := by decide
  have a2 : (EFFECT_BASE + 32#64) + 16#64 = EFFECT_BASE + 48#64 := by decide
  have a3 : (EFFECT_BASE + 32#64) + 24#64 = EFFECT_BASE + 56#64 := by decide
  rw [e0, e4, a1, a2, a3]

/-- Helper lemma for the 6-instruction epilogue writing `[w0, w1]` to `OUT_BASE[0..1]` and
    returning `(status, reply, 0)` with zero effects (used by both `dup` and `reject`). -/
private theorem exec_store2_ret0 (s : MachineState) (idx : Nat) (stImm : BitVec 12)
    (w0 w1 : Word)
    (hsc : s.code = loadWords CODE_BASE rmqPgWorkerWords)
    (hpc : s.pc = CODE_BASE + BitVec.ofNat 64 (4 * idx))
    (hx1 : s.getReg .x1 = HALT_ADDR)
    (hx5 : s.getReg .x5 = w0) (hx6 : s.getReg .x6 = w1) (hx16 : s.getReg .x16 = OUT_BASE)
    (h0 : rmqPgWorkerWords[idx]? = some (encode (.SD .x16 .x5 0#12)))
    (h1 : rmqPgWorkerWords[idx + 1]? = some (encode (.SD .x16 .x6 8#12)))
    (h2 : rmqPgWorkerWords[idx + 2]? = some (encode (.ADDI .x10 .x0 stImm)))
    (h3 : rmqPgWorkerWords[idx + 3]? = some (encode (.ADDI .x11 .x0 0#12)))
    (h4 : rmqPgWorkerWords[idx + 4]? = some (encode (.ADDI .x12 .x0 0#12)))
    (h5 : rmqPgWorkerWords[idx + 5]? = some (encode (.JALR .x0 .x1 0#12)))
    (hb : 4 * (idx + 6) < 2 ^ 64) :
    ∃ s', stepN 6 s = some s' ∧ s'.pc = HALT_ADDR ∧
      s'.cost = s.cost + { alu := 3, mem := 2, branch := 1, mulDiv := 0 } ∧
      s'.getReg .x10 = BitVec.signExtend 64 stImm ∧
      s'.getReg .x11 = 0#64 ∧
      s'.getReg .x12 = 0#64 ∧
      readOutWords s'.mem 2 = [w0, w1] ∧
      readEffects s'.mem 0 = [] := by
  have hpcAdd : ∀ (d : Nat), d < 5 →
      (CODE_BASE + BitVec.ofNat 64 (4 * (idx + d))) + 4#64 =
        CODE_BASE + BitVec.ofNat 64 (4 * (idx + (d + 1))) := by
    intro d hd
    rw [BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  have hsd0Addr : isValidAlignedAddr (s.getReg .x16 + BitVec.signExtend 64 0#12) 8 = true := by
    rw [hx16, add_zero_imm]; exact outBase_valid_dword 0 (by unfold MAX_ARRAY_LEN; decide)
  obtain ⟨s1, hs1, hp1', hc1', hm1', hco1, hr1⟩ :=
    mk_step_mem (step_SD s .x16 .x5 0#12 (fetch_at_code rmqPgWorkerWords s idx _ hsc hpc h0 (by omega)) hsd0Addr)
  have hp1 : s1.pc = CODE_BASE + BitVec.ofNat 64 (4 * (idx + 1)) := by
    rw [hp1', hpc]; simpa using hpcAdd 0 (by decide)
  have hc1 : s1.code = loadWords CODE_BASE rmqPgWorkerWords := by rw [hc1', hsc]
  have hsd1Addr : isValidAlignedAddr (s1.getReg .x16 + BitVec.signExtend 64 8#12) 8 = true := by
    rw [hr1, hx16]; exact outBase_valid_dword 1 (by unfold MAX_ARRAY_LEN; decide)
  obtain ⟨s2, hs2, hp2', hc2', hm2', hco2, hr2⟩ :=
    mk_step_mem (step_SD s1 .x16 .x6 8#12 (fetch_at_code rmqPgWorkerWords s1 (idx + 1) _ hc1 hp1 h1 (by omega)) hsd1Addr)
  have hp2 : s2.pc = CODE_BASE + BitVec.ofNat 64 (4 * (idx + 2)) := by
    rw [hp2', hp1]; exact hpcAdd 1 (by decide)
  have hc2 : s2.code = loadWords CODE_BASE rmqPgWorkerWords := by rw [hc2', hc1]
  obtain ⟨s3, hs3, hp3', hc3', hm3', hco3, hr3⟩ :=
    mk_step_reg (by decide) (step_ADDI s2 .x10 .x0 stImm (fetch_at_code rmqPgWorkerWords s2 (idx + 2) _ hc2 hp2 h2 (by omega)))
  have hp3 : s3.pc = CODE_BASE + BitVec.ofNat 64 (4 * (idx + 3)) := by
    rw [hp3', hp2]; exact hpcAdd 2 (by decide)
  have hc3 : s3.code = loadWords CODE_BASE rmqPgWorkerWords := by rw [hc3', hc2]
  obtain ⟨s4, hs4, hp4', hc4', hm4', hco4, hr4⟩ :=
    mk_step_reg (by decide) (step_ADDI s3 .x11 .x0 0#12 (fetch_at_code rmqPgWorkerWords s3 (idx + 3) _ hc3 hp3 h3 (by omega)))
  have hp4 : s4.pc = CODE_BASE + BitVec.ofNat 64 (4 * (idx + 4)) := by
    rw [hp4', hp3]; exact hpcAdd 3 (by decide)
  have hc4 : s4.code = loadWords CODE_BASE rmqPgWorkerWords := by rw [hc4', hc3]
  obtain ⟨s5, hs5, hp5', hc5', hm5', hco5, hr5⟩ :=
    mk_step_reg (by decide) (step_ADDI s4 .x12 .x0 0#12 (fetch_at_code rmqPgWorkerWords s4 (idx + 4) _ hc4 hp4 h4 (by omega)))
  have hp5 : s5.pc = CODE_BASE + BitVec.ofNat 64 (4 * (idx + 5)) := by
    rw [hp5', hp4]; exact hpcAdd 4 (by decide)
  have hc5 : s5.code = loadWords CODE_BASE rmqPgWorkerWords := by rw [hc5', hc4]
  have hx1_5 : s5.getReg .x1 = HALT_ADDR := by simp [hr5, hr4, hr3, hr2, hr1, hx1]
  have hs6r := step_JALR s5 .x0 .x1 0#12 (fetch_at_code rmqPgWorkerWords s5 (idx + 5) _ hc5 hp5 h5 (by omega)) (by rw [hx1_5]; rfl)
  simp only [MachineState.setReg_x0] at hs6r
  obtain ⟨s6, hs6, hp6', _, hm6', hco6, hr6⟩ := mk_step_pc hs6r
  have hmEq : s6.mem = writeDword (writeDword s.mem (OUT_BASE + BitVec.ofNat 64 (8 * 0)) w0)
      (OUT_BASE + BitVec.ofNat 64 (8 * 1)) w1 := by
    simp only [hm6', hm5', hm4', hm3', hm2', hm1', hr1, hx16, hx6, hx5, add_zero_imm]; rfl
  refine ⟨s6,
    by rw [stepN_cons 5 s s1 hs1, stepN_cons 4 s1 s2 hs2, stepN_cons 3 s2 s3 hs3,
           stepN_cons 2 s3 s4 hs4, stepN_cons 1 s4 s5 hs5, stepN_cons 0 s5 s6 hs6, stepN_zero],
    by rw [hp6', hx1_5]; rfl,
    by rw [hco6, hco5, hco4, hco3, hco2, hco1,
           CostVec.add_assoc, CostVec.add_assoc, CostVec.add_assoc, CostVec.add_assoc, CostVec.add_assoc]; rfl,
    by simp [hr6, hr5, hr4, hr3], by simp [hr6, hr5, hr4], by simp [hr6, hr5],
    ?_, rfl⟩
  rw [readOutWords_two, hmEq]
  have hr0 : readDword (writeDword (writeDword s.mem (OUT_BASE + BitVec.ofNat 64 (8 * 0)) w0)
      (OUT_BASE + BitVec.ofNat 64 (8 * 1)) w1) (OUT_BASE + BitVec.ofNat 64 (8 * 0)) = w0 := by
    rw [readDword_writeDword_diff_slot _ OUT_BASE 1 0 w1 (by have : OUT_BASE.toNat = 0x40004000 := rfl; omega) (by decide)]
    exact readDword_writeDword_same _ _ _
  have hr1' : readDword (writeDword (writeDword s.mem (OUT_BASE + BitVec.ofNat 64 (8 * 0)) w0)
      (OUT_BASE + BitVec.ofNat 64 (8 * 1)) w1) (OUT_BASE + BitVec.ofNat 64 (8 * 1)) = w1 :=
    readDword_writeDword_same _ _ _
  exact List.cons.injEq .. |>.mpr ⟨by simpa using hr0, List.cons.injEq .. |>.mpr ⟨by simp [hr1'], rfl⟩⟩

/-- Helper lemma for the 18-instruction fresh commit-before-ACK path (idx 10..27). -/
private theorem exec_fresh_commit_ack (s : MachineState) (bitset count msgId payload tag mask : Word)
    (hsc : s.code = loadWords CODE_BASE rmqPgWorkerWords)
    (hpc : s.pc = CODE_BASE + 40#64)
    (hx1 : s.getReg .x1 = HALT_ADDR)
    (hx5 : s.getReg .x5 = bitset) (hx6 : s.getReg .x6 = count)
    (hx13 : s.getReg .x13 = msgId) (hx14 : s.getReg .x14 = payload) (hx15 : s.getReg .x15 = tag)
    (hx16 : s.getReg .x16 = OUT_BASE) (hx17 : s.getReg .x17 = EFFECT_BASE)
    (hx28 : s.getReg .x28 = mask) :
    ∃ s', stepN 18 s = some s' ∧ s'.pc = HALT_ADDR ∧
      s'.cost = s.cost + { alu := 7, mem := 10, branch := 1, mulDiv := 0 } ∧
      s'.getReg .x10 = 0#64 ∧
      s'.getReg .x11 = 1#64 ∧
      s'.getReg .x12 = 2#64 ∧
      readOutWords s'.mem 2 = [bitset ||| mask, count + 1#64] ∧
      readEffects s'.mem 2 = [pgCommitEffect tag msgId payload, rmqAckEffect tag msgId] := by
  have hc10 := fetch_at rmqPgWorkerWords 10 (.OR   .x5  .x5  .x28)  (by decide) (by decide)
  have hc11 := fetch_at rmqPgWorkerWords 11 (.ADDI .x6  .x6  1#12)  (by decide) (by decide)
  have hc12 := fetch_at rmqPgWorkerWords 12 (.SD   .x16 .x5  0#12)  (by decide) (by decide)
  have hc13 := fetch_at rmqPgWorkerWords 13 (.SD   .x16 .x6  8#12)  (by decide) (by decide)
  have hc14 := fetch_at rmqPgWorkerWords 14 (.ADDI .x30 .x0  1#12)  (by decide) (by decide)
  have hc15 := fetch_at rmqPgWorkerWords 15 (.SD   .x17 .x30 0#12)  (by decide) (by decide)
  have hc16 := fetch_at rmqPgWorkerWords 16 (.SD   .x17 .x15 8#12)  (by decide) (by decide)
  have hc17 := fetch_at rmqPgWorkerWords 17 (.SD   .x17 .x13 16#12) (by decide) (by decide)
  have hc18 := fetch_at rmqPgWorkerWords 18 (.SD   .x17 .x14 24#12) (by decide) (by decide)
  have hc19 := fetch_at rmqPgWorkerWords 19 (.ADDI .x30 .x0  2#12)  (by decide) (by decide)
  have hc20 := fetch_at rmqPgWorkerWords 20 (.SD   .x17 .x30 32#12) (by decide) (by decide)
  have hc21 := fetch_at rmqPgWorkerWords 21 (.SD   .x17 .x15 40#12) (by decide) (by decide)
  have hc22 := fetch_at rmqPgWorkerWords 22 (.SD   .x17 .x13 48#12) (by decide) (by decide)
  have hc23 := fetch_at rmqPgWorkerWords 23 (.SD   .x17 .x0  56#12) (by decide) (by decide)
  have hc24 := fetch_at rmqPgWorkerWords 24 (.ADDI .x10 .x0  0#12)  (by decide) (by decide)
  have hc25 := fetch_at rmqPgWorkerWords 25 (.ADDI .x11 .x0  1#12)  (by decide) (by decide)
  have hc26 := fetch_at rmqPgWorkerWords 26 (.ADDI .x12 .x0  2#12)  (by decide) (by decide)
  have hc27 := fetch_at rmqPgWorkerWords 27 (.JALR .x0  .x1  0#12)  (by decide) (by decide)
  obtain ⟨s1, hs1, hp1', hcd1', hm1', hco1, hr1⟩ := mk_step_reg (by decide) (step_OR s .x5 .x5 .x28 (by rw [hsc, hpc]; exact hc10))
  have hp1 : s1.pc = CODE_BASE + 44#64 := by rw [hp1', hpc]; rfl
  have hcd1 : s1.code = loadWords CODE_BASE rmqPgWorkerWords := by rw [hcd1', hsc]
  obtain ⟨s2, hs2, hp2', hcd2', hm2', hco2, hr2⟩ := mk_step_reg (by decide) (step_ADDI s1 .x6 .x6 1#12 (by rw [hcd1, hp1]; exact hc11))
  have hp2 : s2.pc = CODE_BASE + 48#64 := by rw [hp2', hp1]; rfl
  have hcd2 : s2.code = loadWords CODE_BASE rmqPgWorkerWords := by rw [hcd2', hcd1]
  have hx5_2 : s2.getReg .x5 = bitset ||| mask := by simp [hr2, hr1, hx5, hx28]
  have hx6_2 : s2.getReg .x6 = count + 1#64 := by simp [hr2, hr1, hx6]
  have hx16_2 : s2.getReg .x16 = OUT_BASE := by simp [hr2, hr1, hx16]
  have hx17_2 : s2.getReg .x17 = EFFECT_BASE := by simp [hr2, hr1, hx17]
  obtain ⟨s3, hs3, hp3', hcd3', hm3', hco3, hr3⟩ := mk_step_mem (step_SD s2 .x16 .x5 0#12 (by rw [hcd2, hp2]; exact hc12)
    (by rw [hx16_2, add_zero_imm]; exact outBase_valid_dword 0 (by unfold MAX_ARRAY_LEN; decide)))
  have hp3 : s3.pc = CODE_BASE + 52#64 := by rw [hp3', hp2]; rfl
  have hcd3 : s3.code = loadWords CODE_BASE rmqPgWorkerWords := by rw [hcd3', hcd2]
  obtain ⟨s4, hs4, hp4', hcd4', hm4', hco4, hr4⟩ := mk_step_mem (step_SD s3 .x16 .x6 8#12 (by rw [hcd3, hp3]; exact hc13)
    (by rw [hr3, hx16_2]; exact outBase_valid_dword 1 (by unfold MAX_ARRAY_LEN; decide)))
  have hp4 : s4.pc = CODE_BASE + 56#64 := by rw [hp4', hp3]; rfl
  have hcd4 : s4.code = loadWords CODE_BASE rmqPgWorkerWords := by rw [hcd4', hcd3]
  obtain ⟨s5, hs5, hp5', hcd5', hm5', hco5, hr5⟩ := mk_step_reg (by decide) (step_ADDI s4 .x30 .x0 1#12 (by rw [hcd4, hp4]; exact hc14))
  have hp5 : s5.pc = CODE_BASE + 60#64 := by rw [hp5', hp4]; rfl
  have hcd5 : s5.code = loadWords CODE_BASE rmqPgWorkerWords := by rw [hcd5', hcd4]
  have hx17_5 : s5.getReg .x17 = EFFECT_BASE := by simp [hr5, hr4, hr3, hx17_2]
  obtain ⟨s6, hs6, hp6', hcd6', hm6', hco6, hr6⟩ := mk_step_mem (step_SD s5 .x17 .x30 0#12 (by rw [hcd5, hp5]; exact hc15)
    (by rw [hx17_5, add_zero_imm]; exact effectBase_valid_dword 0 (by unfold MAX_EFFECTS; decide)))
  have hp6 : s6.pc = CODE_BASE + 64#64 := by rw [hp6', hp5]; rfl
  have hcd6 : s6.code = loadWords CODE_BASE rmqPgWorkerWords := by rw [hcd6', hcd5]
  obtain ⟨s7, hs7, hp7', hcd7', hm7', hco7, hr7⟩ := mk_step_mem (step_SD s6 .x17 .x15 8#12 (by rw [hcd6, hp6]; exact hc16)
    (by rw [hr6, hx17_5]; exact effectBase_valid_dword 1 (by unfold MAX_EFFECTS; decide)))
  have hp7 : s7.pc = CODE_BASE + 68#64 := by rw [hp7', hp6]; rfl
  have hcd7 : s7.code = loadWords CODE_BASE rmqPgWorkerWords := by rw [hcd7', hcd6]
  obtain ⟨s8, hs8, hp8', hcd8', hm8', hco8, hr8⟩ := mk_step_mem (step_SD s7 .x17 .x13 16#12 (by rw [hcd7, hp7]; exact hc17)
    (by rw [hr7, hr6, hx17_5]; exact effectBase_valid_dword 2 (by unfold MAX_EFFECTS; decide)))
  have hp8 : s8.pc = CODE_BASE + 72#64 := by rw [hp8', hp7]; rfl
  have hcd8 : s8.code = loadWords CODE_BASE rmqPgWorkerWords := by rw [hcd8', hcd7]
  obtain ⟨s9, hs9, hp9', hcd9', hm9', hco9, hr9⟩ := mk_step_mem (step_SD s8 .x17 .x14 24#12 (by rw [hcd8, hp8]; exact hc18)
    (by rw [hr8, hr7, hr6, hx17_5]; exact effectBase_valid_dword 3 (by unfold MAX_EFFECTS; decide)))
  have hp9 : s9.pc = CODE_BASE + 76#64 := by rw [hp9', hp8]; rfl
  have hcd9 : s9.code = loadWords CODE_BASE rmqPgWorkerWords := by rw [hcd9', hcd8]
  obtain ⟨s10, hs10, hp10', hcd10', hm10', hco10, hr10⟩ := mk_step_reg (by decide) (step_ADDI s9 .x30 .x0 2#12 (by rw [hcd9, hp9]; exact hc19))
  have hp10 : s10.pc = CODE_BASE + 80#64 := by rw [hp10', hp9]; rfl
  have hcd10 : s10.code = loadWords CODE_BASE rmqPgWorkerWords := by rw [hcd10', hcd9]
  have hx17_10 : s10.getReg .x17 = EFFECT_BASE := by simp [hr10, hr9, hr8, hr7, hr6, hx17_5]
  obtain ⟨s11, hs11, hp11', hcd11', hm11', hco11, hr11⟩ := mk_step_mem (step_SD s10 .x17 .x30 32#12 (by rw [hcd10, hp10]; exact hc20)
    (by rw [hx17_10]; exact effectBase_valid_dword 4 (by unfold MAX_EFFECTS; decide)))
  have hp11 : s11.pc = CODE_BASE + 84#64 := by rw [hp11', hp10]; rfl
  have hcd11 : s11.code = loadWords CODE_BASE rmqPgWorkerWords := by rw [hcd11', hcd10]
  obtain ⟨s12, hs12, hp12', hcd12', hm12', hco12, hr12⟩ := mk_step_mem (step_SD s11 .x17 .x15 40#12 (by rw [hcd11, hp11]; exact hc21)
    (by rw [hr11, hx17_10]; exact effectBase_valid_dword 5 (by unfold MAX_EFFECTS; decide)))
  have hp12 : s12.pc = CODE_BASE + 88#64 := by rw [hp12', hp11]; rfl
  have hcd12 : s12.code = loadWords CODE_BASE rmqPgWorkerWords := by rw [hcd12', hcd11]
  obtain ⟨s13, hs13, hp13', hcd13', hm13', hco13, hr13⟩ := mk_step_mem (step_SD s12 .x17 .x13 48#12 (by rw [hcd12, hp12]; exact hc22)
    (by rw [hr12, hr11, hx17_10]; exact effectBase_valid_dword 6 (by unfold MAX_EFFECTS; decide)))
  have hp13 : s13.pc = CODE_BASE + 92#64 := by rw [hp13', hp12]; rfl
  have hcd13 : s13.code = loadWords CODE_BASE rmqPgWorkerWords := by rw [hcd13', hcd12]
  obtain ⟨s14, hs14, hp14', hcd14', hm14', hco14, hr14⟩ := mk_step_mem (step_SD s13 .x17 .x0 56#12 (by rw [hcd13, hp13]; exact hc23)
    (by rw [hr13, hr12, hr11, hx17_10]; exact effectBase_valid_dword 7 (by unfold MAX_EFFECTS; decide)))
  have hp14 : s14.pc = CODE_BASE + 96#64 := by rw [hp14', hp13]; rfl
  have hcd14 : s14.code = loadWords CODE_BASE rmqPgWorkerWords := by rw [hcd14', hcd13]
  obtain ⟨s15, hs15, hp15', hcd15', hm15', hco15, hr15⟩ := mk_step_reg (by decide) (step_ADDI s14 .x10 .x0 0#12 (by rw [hcd14, hp14]; exact hc24))
  have hp15 : s15.pc = CODE_BASE + 100#64 := by rw [hp15', hp14]; rfl
  have hcd15 : s15.code = loadWords CODE_BASE rmqPgWorkerWords := by rw [hcd15', hcd14]
  obtain ⟨s16, hs16, hp16', hcd16', hm16', hco16, hr16⟩ := mk_step_reg (by decide) (step_ADDI s15 .x11 .x0 1#12 (by rw [hcd15, hp15]; exact hc25))
  have hp16 : s16.pc = CODE_BASE + 104#64 := by rw [hp16', hp15]; rfl
  have hcd16 : s16.code = loadWords CODE_BASE rmqPgWorkerWords := by rw [hcd16', hcd15]
  obtain ⟨s17, hs17, hp17', hcd17', hm17', hco17, hr17⟩ := mk_step_reg (by decide) (step_ADDI s16 .x12 .x0 2#12 (by rw [hcd16, hp16]; exact hc26))
  have hp17 : s17.pc = CODE_BASE + 108#64 := by rw [hp17', hp16]; rfl
  have hcd17 : s17.code = loadWords CODE_BASE rmqPgWorkerWords := by rw [hcd17', hcd16]
  have hx1_17 : s17.getReg .x1 = HALT_ADDR := by
    simp [hr17, hr16, hr15, hr14, hr13, hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx1]
  have hs18r := step_JALR s17 .x0 .x1 0#12 (by rw [hcd17, hp17]; exact hc27) (by rw [hx1_17]; rfl)
  simp only [MachineState.setReg_x0] at hs18r
  obtain ⟨s18, hs18, hp18', _, hm18', hco18, hr18⟩ := mk_step_pc hs18r
  have hrun18 : stepN 18 s = some s18 := by
    rw [stepN_cons 17 s s1 hs1, stepN_cons 16 s1 s2 hs2, stepN_cons 15 s2 s3 hs3,
        stepN_cons 14 s3 s4 hs4, stepN_cons 13 s4 s5 hs5, stepN_cons 12 s5 s6 hs6,
        stepN_cons 11 s6 s7 hs7, stepN_cons 10 s7 s8 hs8, stepN_cons 9 s8 s9 hs9,
        stepN_cons 8 s9 s10 hs10, stepN_cons 7 s10 s11 hs11, stepN_cons 6 s11 s12 hs12,
        stepN_cons 5 s12 s13 hs13, stepN_cons 4 s13 s14 hs14, stepN_cons 3 s14 s15 hs15,
        stepN_cons 2 s15 s16 hs16, stepN_cons 1 s16 s17 hs17, stepN_cons 0 s17 s18 hs18, stepN_zero]
  -- Simplify final memory expression cleanly
  let mOut := writeDword (writeDword s.mem (OUT_BASE + BitVec.ofNat 64 (8 * 0)) (bitset ||| mask))
                (OUT_BASE + BitVec.ofNat 64 (8 * 1)) (count + 1#64)
  let mEff := writeDword (writeDword (writeDword (writeDword
              (writeDword (writeDword (writeDword (writeDword mOut
                (EFFECT_BASE + BitVec.ofNat 64 (8 * 0)) 1#64)
                (EFFECT_BASE + BitVec.ofNat 64 (8 * 1)) tag)
                (EFFECT_BASE + BitVec.ofNat 64 (8 * 2)) msgId)
                (EFFECT_BASE + BitVec.ofNat 64 (8 * 3)) payload)
                (EFFECT_BASE + BitVec.ofNat 64 (8 * 4)) 2#64)
                (EFFECT_BASE + BitVec.ofNat 64 (8 * 5)) tag)
                (EFFECT_BASE + BitVec.ofNat 64 (8 * 6)) msgId)
                (EFFECT_BASE + BitVec.ofNat 64 (8 * 7)) 0#64
  have hm18Eq : s18.mem = mEff := by
    have hr3_16 : s3.getReg .x16 = OUT_BASE := by rw [hr3, hx16_2]
    have hr3_6  : s3.getReg .x6 = count + 1#64 := by rw [hr3, hx6_2]
    have hr6_17 : s6.getReg .x17 = EFFECT_BASE := by rw [hr6, hx17_5]
    have hr7_17 : s7.getReg .x17 = EFFECT_BASE := by rw [hr7, hr6_17]
    have hr8_17 : s8.getReg .x17 = EFFECT_BASE := by rw [hr8, hr7_17]
    have hr11_17 : s11.getReg .x17 = EFFECT_BASE := by rw [hr11, hx17_10]
    have hr12_17 : s12.getReg .x17 = EFFECT_BASE := by rw [hr12, hr11_17]
    have hr13_17 : s13.getReg .x17 = EFFECT_BASE := by rw [hr13, hr12_17]
    have h15 : s5.getReg .x30 = 1#64 := by simp [hr5]
    have h16 : s6.getReg .x15 = tag := by simp [hr6, hr5, hr4, hr3, hr2, hr1, hx15]
    have h17 : s7.getReg .x13 = msgId := by simp [hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx13]
    have h18 : s8.getReg .x14 = payload := by simp [hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx14]
    have h20 : s10.getReg .x30 = 2#64 := by simp [hr10]
    have h21 : s11.getReg .x15 = tag := by simp [hr11, hr10, hr9, hr8, hr7, h16]
    have h22 : s12.getReg .x13 = msgId := by simp [hr12, hr11, hr10, hr9, hr8, h17]
    have h23 : s13.getReg .x0 = 0#64 := rfl
    rw [hm18', hm17', hm16', hm15', hm14', hm13', hm12', hm11', hm10', hm9', hm8', hm7', hm6', hm5', hm4', hm3', hm2', hm1']
    rw [hr13_17, hr12_17, hr11_17, hx17_10, h20, h21, h22, h23]
    rw [hr8_17, hr7_17, hr6_17, hx17_5, h15, h16, h17, h18]
    rw [hr3_16, hr3_6, hx16_2, hx5_2]
    rfl
  have hreadOut : ∀ k, k < 2 → readDword mEff (OUT_BASE + BitVec.ofNat 64 (8 * k)) =
      readDword mOut (OUT_BASE + BitVec.ofNat 64 (8 * k)) := by
    intro k hk
    have hstep : ∀ (m : Word → BitVec 8) (j : Nat) (hj : j < 8) (v : Word),
        readDword (writeDword m (EFFECT_BASE + BitVec.ofNat 64 (8 * j)) v) (OUT_BASE + BitVec.ofNat 64 (8 * k)) =
        readDword m (OUT_BASE + BitVec.ofNat 64 (8 * k)) := fun m j hj v =>
      readDword_writeDword_diff_region m EFFECT_BASE OUT_BASE j k v
        (by have : EFFECT_BASE.toNat = 0x40006000 := rfl; omega)
        (by have : OUT_BASE.toNat = 0x40004000 := rfl; omega)
        (Or.inr (by have h1 : OUT_BASE.toNat = 0x40004000 := rfl; have h2 : EFFECT_BASE.toNat = 0x40006000 := rfl; omega))
    dsimp only [mEff]
    rw [hstep _ 7 (by decide), hstep _ 6 (by decide), hstep _ 5 (by decide), hstep _ 4 (by decide),
        hstep _ 3 (by decide), hstep _ 2 (by decide), hstep _ 1 (by decide), hstep _ 0 (by decide)]
  have hreadEffSlot : ∀ (m : Word → BitVec 8) (j1 j2 : Nat) (v : Word), j1 < 8 → j2 < 8 → j1 ≠ j2 →
      readDword (writeDword m (EFFECT_BASE + BitVec.ofNat 64 (8 * j1)) v) (EFFECT_BASE + BitVec.ofNat 64 (8 * j2)) =
      readDword m (EFFECT_BASE + BitVec.ofNat 64 (8 * j2)) := fun m j1 j2 v h1 h2 hne =>
    readDword_writeDword_diff_slot m EFFECT_BASE j1 j2 v (by have : EFFECT_BASE.toNat = 0x40006000 := rfl; omega) hne
  refine ⟨s18, hrun18, by rw [hp18', hx1_17]; rfl,
    by rw [hco18, hco17, hco16, hco15, hco14, hco13, hco12, hco11, hco10, hco9, hco8, hco7,
           hco6, hco5, hco4, hco3, hco2, hco1]
       simp only [CostVec.add_assoc]; rfl,
    by simp [hr18, hr17, hr16, hr15], by simp [hr18, hr17, hr16], by simp [hr18, hr17], ?_, ?_⟩
  · rw [readOutWords_two, hm18Eq]
    have h0 : readDword mEff OUT_BASE = bitset ||| mask := by
      have ha := hreadOut 0 (by decide)
      simp only [Nat.mul_zero, BitVec.add_zero] at ha
      rw [ha, show readDword mOut OUT_BASE = readDword mOut (OUT_BASE + BitVec.ofNat 64 (8 * 0)) by simp]
      dsimp only [mOut]
      rw [readDword_writeDword_diff_slot _ OUT_BASE 1 0 _ (by have : OUT_BASE.toNat = 0x40004000 := rfl; omega) (by decide)]
      exact readDword_writeDword_same _ _ _
    have h1 : readDword mEff (OUT_BASE + 8#64) = count + 1#64 := by
      have ha := hreadOut 1 (by decide)
      simpa [mOut, readDword_writeDword_same] using ha
    rw [h0, h1]
  · rw [readEffects_two, hm18Eq]
    have e0 : readDword mEff EFFECT_BASE = 1#64 := by
      rw [show EFFECT_BASE = EFFECT_BASE + BitVec.ofNat 64 (8 * 0) by simp]
      dsimp only [mEff]
      rw [hreadEffSlot _ 7 0 _ (by decide) (by decide) (by decide),
          hreadEffSlot _ 6 0 _ (by decide) (by decide) (by decide),
          hreadEffSlot _ 5 0 _ (by decide) (by decide) (by decide),
          hreadEffSlot _ 4 0 _ (by decide) (by decide) (by decide),
          hreadEffSlot _ 3 0 _ (by decide) (by decide) (by decide),
          hreadEffSlot _ 2 0 _ (by decide) (by decide) (by decide),
          hreadEffSlot _ 1 0 _ (by decide) (by decide) (by decide),
          readDword_writeDword_same]
    have e1 : readDword mEff (EFFECT_BASE + 8#64) = tag := by
      rw [show (8#64 : Word) = BitVec.ofNat 64 (8 * 1) by rfl]; dsimp only [mEff]
      rw [hreadEffSlot _ 7 1 _ (by decide) (by decide) (by decide),
          hreadEffSlot _ 6 1 _ (by decide) (by decide) (by decide),
          hreadEffSlot _ 5 1 _ (by decide) (by decide) (by decide),
          hreadEffSlot _ 4 1 _ (by decide) (by decide) (by decide),
          hreadEffSlot _ 3 1 _ (by decide) (by decide) (by decide),
          hreadEffSlot _ 2 1 _ (by decide) (by decide) (by decide),
          readDword_writeDword_same]
    have e2 : readDword mEff (EFFECT_BASE + 16#64) = msgId := by
      rw [show (16#64 : Word) = BitVec.ofNat 64 (8 * 2) by rfl]; dsimp only [mEff]
      rw [hreadEffSlot _ 7 2 _ (by decide) (by decide) (by decide),
          hreadEffSlot _ 6 2 _ (by decide) (by decide) (by decide),
          hreadEffSlot _ 5 2 _ (by decide) (by decide) (by decide),
          hreadEffSlot _ 4 2 _ (by decide) (by decide) (by decide),
          hreadEffSlot _ 3 2 _ (by decide) (by decide) (by decide),
          readDword_writeDword_same]
    have e3 : readDword mEff (EFFECT_BASE + 24#64) = payload := by
      rw [show (24#64 : Word) = BitVec.ofNat 64 (8 * 3) by rfl]; dsimp only [mEff]
      rw [hreadEffSlot _ 7 3 _ (by decide) (by decide) (by decide),
          hreadEffSlot _ 6 3 _ (by decide) (by decide) (by decide),
          hreadEffSlot _ 5 3 _ (by decide) (by decide) (by decide),
          hreadEffSlot _ 4 3 _ (by decide) (by decide) (by decide),
          readDword_writeDword_same]
    have e4 : readDword mEff (EFFECT_BASE + 32#64) = 2#64 := by
      rw [show (32#64 : Word) = BitVec.ofNat 64 (8 * 4) by rfl]; dsimp only [mEff]
      rw [hreadEffSlot _ 7 4 _ (by decide) (by decide) (by decide),
          hreadEffSlot _ 6 4 _ (by decide) (by decide) (by decide),
          hreadEffSlot _ 5 4 _ (by decide) (by decide) (by decide),
          readDword_writeDword_same]
    have e5 : readDword mEff (EFFECT_BASE + 40#64) = tag := by
      rw [show (40#64 : Word) = BitVec.ofNat 64 (8 * 5) by rfl]; dsimp only [mEff]
      rw [hreadEffSlot _ 7 5 _ (by decide) (by decide) (by decide),
          hreadEffSlot _ 6 5 _ (by decide) (by decide) (by decide),
          readDword_writeDword_same]
    have e6 : readDword mEff (EFFECT_BASE + 48#64) = msgId := by
      rw [show (48#64 : Word) = BitVec.ofNat 64 (8 * 6) by rfl]; dsimp only [mEff]
      rw [hreadEffSlot _ 7 6 _ (by decide) (by decide) (by decide),
          readDword_writeDword_same]
    have e7 : readDword mEff (EFFECT_BASE + 56#64) = 0#64 := by
      rw [show (56#64 : Word) = BitVec.ofNat 64 (8 * 7) by rfl]; dsimp only [mEff]
      exact readDword_writeDword_same _ _ _
    rw [e0, e1, e2, e3, e4, e5, e6, e7]
    rfl

/-- End-to-end 6-kernel-verified RV64IM single-step theorem for `rmq_pg_worker.bin`:
    for EVERY state `[bitset, count]` and EVERY `(cmd, msgId, payload, tag)`,
    `V3BinWords.rmqPgWorkerWords` halts at `HALT_ADDR` in `≤ 512` steps, emits `≤ 2 ≤ 4` effects,
    and produces the exact `rmqPgExpected` status, reply, postState, and ordered effect list! -/
theorem rmqPgWorker_rv64_step_correct (bitset count cmd msgId payload tag : Word) :
    let exp := rmqPgExpected bitset count cmd msgId payload tag
    ∃ steps s',
      stepN steps (initMachineState rmqPgWorkerWords [bitset, count] cmd msgId payload tag) = some s' ∧
      s'.pc = HALT_ADDR ∧
      s'.cost.total ≤ 512 ∧
      (s'.getReg .x12).toNat ≤ 4 ∧
      s'.getReg .x10 = exp.status ∧
      s'.getReg .x11 = exp.reply ∧
      readOutWords s'.mem 2 = exp.postState ∧
      readEffects s'.mem (s'.getReg .x12).toNat = exp.effects := by
  have hc0 := fetch_at rmqPgWorkerWords 0 (.LD   .x5  .x10 0#12)   (by decide) (by decide)
  have hc1 := fetch_at rmqPgWorkerWords 1 (.LD   .x6  .x10 8#12)   (by decide) (by decide)
  have hc2 := fetch_at rmqPgWorkerWords 2 (.BNE  .x12 .x0  128#13) (by decide) (by decide)
  have hc3 := fetch_at rmqPgWorkerWords 3 (.ADDI .x7  .x0  64#12)  (by decide) (by decide)
  have hc4 := fetch_at rmqPgWorkerWords 4 (.BGEU .x13 .x7  120#13) (by decide) (by decide)
  have hc5 := fetch_at rmqPgWorkerWords 5 (.BEQ  .x15 .x0  116#13) (by decide) (by decide)
  have hc6 := fetch_at rmqPgWorkerWords 6 (.ADDI .x28 .x0  1#12)   (by decide) (by decide)
  have hc7 := fetch_at rmqPgWorkerWords 7 (.SLL  .x28 .x28 .x13)   (by decide) (by decide)
  have hc8 := fetch_at rmqPgWorkerWords 8 (.AND  .x29 .x5  .x28)   (by decide) (by decide)
  have hc9 := fetch_at rmqPgWorkerWords 9 (.BNE  .x29 .x0  76#13)  (by decide) (by decide)
  let s0 := initMachineState rmqPgWorkerWords [bitset, count] cmd msgId payload tag
  obtain ⟨s1, hs1, hp1', hcd1', hm1', hco1, hr1⟩ := mk_step_reg (by decide)
    (step_LD s0 .x5 .x10 0#12 (by simp only [s0, initMachineState_code, initMachineState_pc]; exact hc0)
      (by simp only [s0, initMachineState_x10, add_zero_imm]; exact inBase_valid_dword 0 (by unfold MAX_ARRAY_LEN; decide)))
  have hp1 : s1.pc = CODE_BASE + 4#64 := by rw [hp1']; rfl
  have hcd1 : s1.code = loadWords CODE_BASE rmqPgWorkerWords := by rw [hcd1']; rfl
  have hx5_1 : s1.getReg .x5 = bitset := by
    rw [hr1]; simp only [↓reduceIte, s0, initMachineState_x10, add_zero_imm, initMachineState_mem]
    have h0 := readDword_initPureMem [bitset, count] 0 (by simp) (by unfold MAX_ARRAY_LEN; simp)
    simp only [Nat.mul_zero, BitVec.ofNat_eq_ofNat, BitVec.add_zero, List.getElem_cons_zero] at h0
    exact h0
  obtain ⟨s2, hs2, hp2', hcd2', hm2', hco2, hr2⟩ := mk_step_reg (by decide)
    (step_LD s1 .x6 .x10 8#12 (by rw [hcd1, hp1]; exact hc1)
      (by simp only [hr1, s0, initMachineState_x10]; exact inBase_valid_dword 1 (by unfold MAX_ARRAY_LEN; decide)))
  have hp2 : s2.pc = CODE_BASE + 8#64 := by rw [hp2', hp1]; rfl
  have hcd2 : s2.code = loadWords CODE_BASE rmqPgWorkerWords := by rw [hcd2', hcd1]
  have hx6_2 : s2.getReg .x6 = count := by
    rw [hr2]; simp only [↓reduceIte, hm1', hr1, s0, initMachineState_x10, initMachineState_mem]
    have h1 := readDword_initPureMem [bitset, count] 1 (by simp) (by unfold MAX_ARRAY_LEN; simp)
    simp only [List.getElem_cons_succ, List.getElem_cons_zero] at h1
    exact h1
  have hx5_2 : s2.getReg .x5 = bitset := by simp [hr2, hx5_1]
  have hx12_2 : s2.getReg .x12 = cmd := by simp [hr2, hr1, s0]
  -- idx 2: BNE x12, x0, +128 (reject if cmd != 0)
  obtain ⟨s3, hs3, hp3', hcd3', hm3', hco3, hr3⟩ := mk_step_pc
    (step_BNE s2 .x12 .x0 128#13 (by rw [hcd2, hp2]; exact hc2) (by decide) (fun _ => by rw [hp2]; rfl))
  have hrun3 : stepN 3 s0 = some s3 := by
    rw [stepN_cons 2 s0 s1 hs1, stepN_cons 1 s1 s2 hs2, stepN_cons 0 s2 s3 hs3, stepN_zero]
  have hco3_eq : s3.cost = { alu := 0, mem := 2, branch := 1, mulDiv := 0 } := by
    rw [hco3, hco2, hco1]; rfl
  cases hcmd : (cmd != 0#64) with
  | true =>
    have hpc3 : s3.pc = CODE_BASE + BitVec.ofNat 64 (4 * 34) := by
      rw [hp3', hx12_2]; simp [hcmd, hp2]; rfl
    obtain ⟨sf, hrR, hpf, hcof, hx10f, hx11f, hx12f, houtf, hefff⟩ :=
      exec_store2_ret0 s3 34 1#12 bitset count (by rw [hcd3', hcd2]) hpc3
        (by simp [hr3, hr2, hr1, s0]) (by simp [hr3, hx5_2]) (by simp [hr3, hx6_2])
        (by simp [hr3, hr2, hr1, s0]) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    refine ⟨9, sf, stepN_trans hrun3 hrR, hpf,
      by rw [hcof, hco3_eq]; decide, by rw [hx12f]; decide, ?_, ?_, ?_, ?_⟩ <;>
      simp [rmqPgExpected, hcmd, hx10f, hx11f, hx12f, houtf, hefff]
  | false =>
    have hpc3 : s3.pc = CODE_BASE + 12#64 := by
      rw [hp3', hx12_2]; simp [hcmd, hp2]; rfl
    have hcd3 : s3.code = loadWords CODE_BASE rmqPgWorkerWords := by rw [hcd3', hcd2]
    obtain ⟨s4, hs4, hp4', hcd4', hm4', hco4, hr4⟩ := mk_step_reg (by decide) (step_ADDI s3 .x7 .x0 64#12 (by rw [hcd3, hpc3]; exact hc3))
    have hp4 : s4.pc = CODE_BASE + 16#64 := by rw [hp4', hpc3]; rfl
    have hcd4 : s4.code = loadWords CODE_BASE rmqPgWorkerWords := by rw [hcd4', hcd3]
    have hx7_4 : s4.getReg .x7 = 64#64 := by simp [hr4]
    have hx13_4 : s4.getReg .x13 = msgId := by simp [hr4, hr3, hr2, hr1, s0]
    obtain ⟨s5, hs5, hp5', hcd5', hm5', hco5, hr5⟩ := mk_step_pc
      (step_BGEU s4 .x13 .x7 120#13 (by rw [hcd4, hp4]; exact hc4) (by decide) (fun _ => by rw [hp4]; rfl))
    have hrun5 : stepN 5 s0 = some s5 :=
      stepN_trans hrun3 (by rw [stepN_cons 1 s3 s4 hs4, stepN_cons 0 s4 s5 hs5, stepN_zero])
    have hco5_eq : s5.cost = { alu := 1, mem := 2, branch := 2, mulDiv := 0 } := by
      rw [hco5, hco4, hco3_eq]; rfl
    cases hmsg : BitVec.ult msgId 64#64 with
    | false =>
      have hpc5 : s5.pc = CODE_BASE + BitVec.ofNat 64 (4 * 34) := by
        rw [hp5', hx13_4, hx7_4, hmsg]; simp [hp4]; rfl
      obtain ⟨sf, hrR, hpf, hcof, hx10f, hx11f, hx12f, houtf, hefff⟩ :=
        exec_store2_ret0 s5 34 1#12 bitset count (by rw [hcd5', hcd4]) hpc5
          (by simp [hr5, hr4, hr3, hr2, hr1, s0]) (by simp [hr5, hr4, hr3, hx5_2]) (by simp [hr5, hr4, hr3, hx6_2])
          (by simp [hr5, hr4, hr3, hr2, hr1, s0]) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      refine ⟨11, sf, stepN_trans hrun5 hrR, hpf,
        by rw [hcof, hco5_eq]; decide, by rw [hx12f]; decide, ?_, ?_, ?_, ?_⟩ <;>
        simp [rmqPgExpected, hcmd, hmsg, hx10f, hx11f, hx12f, houtf, hefff]
    | true =>
      have hpc5 : s5.pc = CODE_BASE + 20#64 := by
        rw [hp5', hx13_4, hx7_4, hmsg]; simp [hp4]; rfl
      have hcd5 : s5.code = loadWords CODE_BASE rmqPgWorkerWords := by rw [hcd5', hcd4]
      have hx15_5 : s5.getReg .x15 = tag := by simp [hr5, hr4, hr3, hr2, hr1, s0]
      obtain ⟨s6, hs6, hp6', hcd6', hm6', hco6, hr6⟩ := mk_step_pc
        (step_BEQ s5 .x15 .x0 116#13 (by rw [hcd5, hpc5]; exact hc5) (by decide) (fun _ => by rw [hpc5]; rfl))
      have hrun6 : stepN 6 s0 = some s6 :=
        stepN_trans hrun5 (by rw [stepN_cons 0 s5 s6 hs6, stepN_zero])
      have hco6_eq : s6.cost = { alu := 1, mem := 2, branch := 3, mulDiv := 0 } := by
        rw [hco6, hco5_eq]; rfl
      cases htag : (tag == 0#64) with
      | true =>
        have hpc6 : s6.pc = CODE_BASE + BitVec.ofNat 64 (4 * 34) := by
          rw [hp6', hx15_5]; simp [htag, hpc5]; rfl
        obtain ⟨sf, hrR, hpf, hcof, hx10f, hx11f, hx12f, houtf, hefff⟩ :=
          exec_store2_ret0 s6 34 1#12 bitset count (by rw [hcd6', hcd5]) hpc6
            (by simp [hr6, hr5, hr4, hr3, hr2, hr1, s0]) (by simp [hr6, hr5, hr4, hr3, hx5_2])
            (by simp [hr6, hr5, hr4, hr3, hx6_2]) (by simp [hr6, hr5, hr4, hr3, hr2, hr1, s0])
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        refine ⟨12, sf, stepN_trans hrun6 hrR, hpf,
          by rw [hcof, hco6_eq]; decide, by rw [hx12f]; decide, ?_, ?_, ?_, ?_⟩ <;>
          simp [rmqPgExpected, hcmd, hmsg, htag, hx10f, hx11f, hx12f, houtf, hefff]
      | false =>
        have hpc6 : s6.pc = CODE_BASE + 24#64 := by
          rw [hp6', hx15_5]; simp [htag, hpc5]; rfl
        have hcd6 : s6.code = loadWords CODE_BASE rmqPgWorkerWords := by rw [hcd6', hcd5]
        obtain ⟨s7, hs7, hp7', hcd7', hm7', hco7, hr7⟩ := mk_step_reg (by decide) (step_ADDI s6 .x28 .x0 1#12 (by rw [hcd6, hpc6]; exact hc6))
        have hp7 : s7.pc = CODE_BASE + 28#64 := by rw [hp7', hpc6]; rfl
        have hcd7 : s7.code = loadWords CODE_BASE rmqPgWorkerWords := by rw [hcd7', hcd6]
        obtain ⟨s8, hs8, hp8', hcd8', hm8', hco8, hr8⟩ := mk_step_reg (by decide) (step_SLL s7 .x28 .x28 .x13 (by rw [hcd7, hp7]; exact hc7))
        have hp8 : s8.pc = CODE_BASE + 32#64 := by rw [hp8', hp7]; rfl
        have hcd8 : s8.code = loadWords CODE_BASE rmqPgWorkerWords := by rw [hcd8', hcd7]
        have hx28_8 : s8.getReg .x28 = 1#64 <<< (msgId.toNat % 64) := by
          rw [hr8]; simp only [↓reduceIte, hr7, hr6, hr5, hx13_4]; rfl
        obtain ⟨s9, hs9, hp9', hcd9', hm9', hco9, hr9⟩ := mk_step_reg (by decide) (step_AND s8 .x29 .x5 .x28 (by rw [hcd8, hp8]; exact hc8))
        have hp9 : s9.pc = CODE_BASE + 36#64 := by rw [hp9', hp8]; rfl
        have hcd9 : s9.code = loadWords CODE_BASE rmqPgWorkerWords := by rw [hcd9', hcd8]
        have hx29_9 : s9.getReg .x29 = bitset &&& (1#64 <<< (msgId.toNat % 64)) := by
          rw [hr9]; simp only [↓reduceIte, hx28_8, hr8, reduceCtorEq, hr7, hr6, hr5, hr4, hr3, hx5_2]
        obtain ⟨s10, hs10, hp10', hcd10', hm10', hco10, hr10⟩ := mk_step_pc
          (step_BNE s9 .x29 .x0 76#13 (by rw [hcd9, hp9]; exact hc9) (by decide) (fun _ => by rw [hp9]; rfl))
        have hrun10 : stepN 10 s0 = some s10 :=
          stepN_trans hrun6 (by rw [stepN_cons 3 s6 s7 hs7, stepN_cons 2 s7 s8 hs8, stepN_cons 1 s8 s9 hs9, stepN_cons 0 s9 s10 hs10, stepN_zero])
        have hco10_eq : s10.cost = { alu := 4, mem := 2, branch := 4, mulDiv := 0 } := by
          rw [hco10, hco9, hco8, hco7, hco6_eq]; rfl
        cases hdup : ((bitset &&& (1#64 <<< (msgId.toNat % 64))) != 0#64) with
        | true =>
          have hpc10 : s10.pc = CODE_BASE + BitVec.ofNat 64 (4 * 28) := by
            rw [hp10', hx29_9]; simp [hdup, hp9]; rfl
          obtain ⟨sf, hrD, hpf, hcof, hx10f, hx11f, hx12f, houtf, hefff⟩ :=
            exec_store2_ret0 s10 28 0#12 bitset count (by rw [hcd10', hcd9]) hpc10
              (by simp [hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, s0])
              (by simp [hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hx5_2])
              (by simp [hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hx6_2])
              (by simp [hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, s0])
              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          refine ⟨16, sf, stepN_trans hrun10 hrD, hpf,
            by rw [hcof, hco10_eq]; decide, by rw [hx12f]; decide, ?_, ?_, ?_, ?_⟩ <;>
            simp [rmqPgExpected, hcmd, hmsg, htag, hdup, hx10f, hx11f, hx12f, houtf, hefff]
        | false =>
          have hpc10 : s10.pc = CODE_BASE + 40#64 := by
            rw [hp10', hx29_9]; simp [hdup, hp9]; rfl
          obtain ⟨sf, hrF, hpf, hcof, hx10f, hx11f, hx12f, houtf, hefff⟩ :=
            exec_fresh_commit_ack s10 bitset count msgId payload tag (1#64 <<< (msgId.toNat % 64))
              (by rw [hcd10', hcd9]) hpc10
              (by simp [hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, s0])
              (by simp [hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hx5_2])
              (by simp [hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hx6_2])
              (by simp [hr10, hr9, hr8, hr7, hr6, hr5, hx13_4])
              (by simp [hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, s0])
              (by simp [hr10, hr9, hr8, hr7, hr6, hx15_5])
              (by simp [hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, s0])
              (by simp [hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, s0])
              (by simp [hr10, hr9, hx28_8])
          refine ⟨28, sf, stepN_trans hrun10 hrF, hpf,
            by rw [hcof, hco10_eq]; decide, by rw [hx12f]; decide, ?_, ?_, ?_, ?_⟩ <;>
            simp [rmqPgExpected, hcmd, hmsg, htag, hdup, hx10f, hx11f, hx12f, houtf, hefff]

/-! ## Multi-Step RV64IM Trace Safety: Zero Double-Writes & Strict Commit-Before-ACK -/

/-- Incoming worker command tuple `(cmd, msgId, payload, deliveryTag)`. -/
structure Rv64WorkerCall where
  cmd     : Word
  msgId   : Word
  payload : Word
  tag     : Word
  deriving DecidableEq, BEq, Repr

/-- Accumulated RV64IM worker state + cumulative effect log across a trace of calls. -/
structure Rv64WorkerTraceState where
  bitset : Word
  count  : Word
  log    : List EffectRecord

def Rv64WorkerTraceState.init : Rv64WorkerTraceState :=
  { bitset := 0#64, count := 0#64, log := [] }

def rv64WorkerTraceStep (st : Rv64WorkerTraceState) (c : Rv64WorkerCall) : Rv64WorkerTraceState :=
  let out := rmqPgExpected st.bitset st.count c.cmd c.msgId c.payload c.tag
  { bitset := out.postState.getD 0 st.bitset
    count  := out.postState.getD 1 st.count
    log    := st.log ++ out.effects }

def rv64WorkerRunTrace (st : Rv64WorkerTraceState) (calls : List Rv64WorkerCall) : Rv64WorkerTraceState :=
  calls.foldl rv64WorkerTraceStep st

/-- Extract all message IDs committed via `PG_COMMIT` in an RV64IM `EffectRecord` log. -/
def pgCommittedMsgIds (log : List EffectRecord) : List Word :=
  log.filterMap (fun e => if e.tag == TAG_PG_COMMIT then some e.arg1 else none)

/-- Strict commit-before-ACK ordering over raw RV64IM `EffectRecord`s:
    every `RMQ_ACK(tag, msgId)` at index `j` is strictly preceded by a `PG_COMMIT(tag, msgId, _)`
    at some index `i < j`. -/
def Rv64CommitBeforeAck (log : List EffectRecord) : Prop :=
  ∀ (j : Nat) (e : EffectRecord),
    log[j]? = some e →
    e.tag = TAG_RMQ_ACK →
    ∃ (i : Nat) (ec : EffectRecord),
      i < j ∧ log[i]? = some ec ∧ ec.tag = TAG_PG_COMMIT ∧ ec.arg0 = e.arg0 ∧ ec.arg1 = e.arg1

private theorem bit_shift_and_or (bs : Word) (m k : Word)
    (hm : m.toNat < 64) (hk : k.toNat < 64) :
    (((bs ||| (1#64 <<< m.toNat)) &&& (1#64 <<< k.toNat)) != 0#64) =
      (decide (k = m) || ((bs &&& (1#64 <<< k.toNat)) != 0#64)) := by
  have honeBit : ∀ t : Nat, (1#64 : Word).getLsbD t = decide (t = 0) := by
    intro t
    cases t with
    | zero => decide
    | succ t' =>
      simp only [BitVec.getLsbD_ofNat, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.succ_ne_zero, decide_false]
      have hge2 : 2 ≤ 2 ^ (t' + 1) := Nat.le_self_pow (by omega) 2
      have hdiv : 1 / 2 ^ (t' + 1) = 0 := Nat.div_eq_of_lt (by omega)
      simp [hdiv]
  have hbit : ∀ (x : Word) (idx : Nat), idx < 64 →
      ((x &&& (1#64 <<< idx)) != 0#64) = x.getLsbD idx := by
    intro x idx hidx
    cases hlsb : x.getLsbD idx with
    | true =>
      have hne : (x &&& (1#64 <<< idx)) ≠ 0#64 := by
        intro hz
        have hget := congrArg (fun v : Word => v.getLsbD idx) hz
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, hidx, decide_true, Bool.true_and,
                   Nat.sub_self, honeBit, hlsb, BitVec.getLsbD_zero] at hget
        simp at hget
      simp [bne, beq_false_of_ne hne]
    | false =>
      have heq : (x &&& (1#64 <<< idx)) = 0#64 := by
        apply BitVec.eq_of_getLsbD_eq
        intro j hj
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_zero, hj, decide_true, Bool.true_and]
        by_cases hji : j = idx
        · subst hji; simp [hlsb]
        · by_cases hle : idx ≤ j
          · have hne0 : j - idx ≠ 0 := by omega
            simp [hle, honeBit, hne0]
          · simp [hle]
      simp [heq]
  rw [hbit _ k.toNat hk, hbit _ k.toNat hk]
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, hk, decide_true, Bool.true_and]
  by_cases hkm : k = m
  · subst hkm
    simp [Nat.sub_self, honeBit]
  · have hneNat : k.toNat ≠ m.toNat := fun h => hkm (BitVec.eq_of_toNat_eq h)
    simp only [hkm, decide_false, Bool.false_or]
    by_cases hle : m.toNat ≤ k.toNat
    · have hne0 : k.toNat - m.toNat ≠ 0 := by omega
      simp [hle, honeBit, hne0]
    · simp [hle]

private theorem pgCommittedMsgIds_append (l1 l2 : List EffectRecord) :
    pgCommittedMsgIds (l1 ++ l2) = pgCommittedMsgIds l1 ++ pgCommittedMsgIds l2 := by
  unfold pgCommittedMsgIds
  exact List.filterMap_append

private theorem nodup_append_one {α : Type} {xs : List α} {x : α}
    (hnd : xs.Nodup) (hnot : x ∉ xs) : (xs ++ [x]).Nodup := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
    simp only [List.cons_append, List.nodup_cons] at hnd ⊢
    refine ⟨fun hm => ?_, ih hnd.2 (fun hy => hnot (List.Mem.tail y hy))⟩
    rw [List.mem_append, List.mem_singleton] at hm
    rcases hm with hy | rfl
    · exact hnd.1 hy
    · exact hnot (List.Mem.head ys)

private def Rv64TraceInv (st : Rv64WorkerTraceState) : Prop :=
  (pgCommittedMsgIds st.log).Nodup ∧
  Rv64CommitBeforeAck st.log ∧
  (∀ m : Word, m ∈ pgCommittedMsgIds st.log → m.toNat < 64) ∧
  (∀ m : Word, m.toNat < 64 → (bitIsSet st.bitset m = true ↔ m ∈ pgCommittedMsgIds st.log))

private theorem rv64WorkerTraceStep_preserves_inv (st : Rv64WorkerTraceState) (c : Rv64WorkerCall)
    (hinv : Rv64TraceInv st) : Rv64TraceInv (rv64WorkerTraceStep st c) := by
  obtain ⟨hnd, hcba, hlt64, hsync⟩ := hinv
  unfold rv64WorkerTraceStep rmqPgExpected
  by_cases hrej : (c.cmd != 0#64 || !(BitVec.ult c.msgId 64#64) || c.tag == 0#64) = true
  · simp only [hrej, ↓reduceIte, List.getD_cons_zero, List.getD_cons_succ, List.append_nil]
    exact ⟨hnd, hcba, hlt64, hsync⟩
  · simp only [hrej, Bool.false_eq_true, ↓reduceIte]
    have hmsgLt : c.msgId.toNat < 64 := by
      by_cases hu : BitVec.ult c.msgId 64#64 = true
      · simp only [BitVec.ult, decide_eq_true_eq] at hu; exact hu
      · simp [hu] at hrej
    have hmod : c.msgId.toNat % 64 = c.msgId.toNat := Nat.mod_eq_of_lt hmsgLt
    by_cases hdup : ((st.bitset &&& (1#64 <<< (c.msgId.toNat % 64))) != 0#64) = true
    · simp only [hdup, ↓reduceIte, List.getD_cons_zero, List.getD_cons_succ, List.append_nil]
      exact ⟨hnd, hcba, hlt64, hsync⟩
    · simp only [hdup, Bool.false_eq_true, ↓reduceIte, List.getD_cons_zero, List.getD_cons_succ]
      have hnotMem : c.msgId ∉ pgCommittedMsgIds st.log := by
        intro hm
        have hset := (hsync c.msgId hmsgLt).mpr hm
        unfold bitIsSet at hset
        exact hdup hset
      have hidsEq : pgCommittedMsgIds (st.log ++ [pgCommitEffect c.tag c.msgId c.payload, rmqAckEffect c.tag c.msgId]) =
          pgCommittedMsgIds st.log ++ [c.msgId] := by
        rw [pgCommittedMsgIds_append]
        rfl
      refine ⟨by rw [hidsEq]; exact nodup_append_one hnd hnotMem, ?_, ?_, ?_⟩
      · intro j e hj htag
        by_cases hlt : j < st.log.length
        · rw [List.getElem?_append_left hlt] at hj
          obtain ⟨i, ec, hij, hi, het, ha0, ha1⟩ := hcba j e hj htag
          exact ⟨i, ec, hij, by rw [List.getElem?_append_left (by omega)]; exact hi, het, ha0, ha1⟩
        · have hge : st.log.length ≤ j := by omega
          rw [List.getElem?_append_right hge] at hj
          match hd : j - st.log.length with
          | 0 =>
            rw [hd] at hj; simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
            subst hj; simp [pgCommitEffect, TAG_PG_COMMIT, TAG_RMQ_ACK] at htag
          | 1 =>
            rw [hd] at hj; simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hj
            subst hj
            refine ⟨st.log.length, pgCommitEffect c.tag c.msgId c.payload, by omega, ?_, rfl, rfl, rfl⟩
            rw [List.getElem?_append_right (Nat.le_refl _)]; simp
          | k + 2 =>
            rw [hd] at hj; simp at hj
      · intro m hm
        rw [hidsEq, List.mem_append, List.mem_singleton] at hm
        rcases hm with hm1 | rfl
        · exact hlt64 m hm1
        · exact hmsgLt
      · intro m hm
        rw [hidsEq, List.mem_append, List.mem_singleton]
        unfold bitIsSet
        rw [hmod, Nat.mod_eq_of_lt hm, bit_shift_and_or st.bitset c.msgId m hmsgLt hm]
        rw [Bool.or_eq_true, decide_eq_true_eq]
        have hs := hsync m hm
        unfold bitIsSet at hs
        rw [Nat.mod_eq_of_lt hm] at hs
        rw [hs]
        exact ⟨Or.symm, Or.symm⟩

/-- Multi-step safety theorem for the REAL RV64IM `rmq_pg_worker.bin` binary over arbitrary
    sequences of deliveries, duplicates, and rejections:
    1. ZERO duplicate Postgres commits (`(pgCommittedMsgIds final.log).Nodup`),
    2. STRICT Postgres-commit-before-RabbitMQ-ACK ordering (`Rv64CommitBeforeAck final.log`). -/
theorem rmqPgWorker_rv64_trace_safety (calls : List Rv64WorkerCall) :
    let finalSt := rv64WorkerRunTrace Rv64WorkerTraceState.init calls
    (pgCommittedMsgIds finalSt.log).Nodup ∧ Rv64CommitBeforeAck finalSt.log := by
  have hinit : Rv64TraceInv Rv64WorkerTraceState.init := by
    refine ⟨List.nodup_nil, ?_, ?_, ?_⟩
    · intro j e hj; simp [Rv64WorkerTraceState.init] at hj
    · intro m hm; simp [Rv64WorkerTraceState.init, pgCommittedMsgIds] at hm
    · intro m _; simp [Rv64WorkerTraceState.init, bitIsSet, pgCommittedMsgIds]
  have hfold : ∀ (cs : List Rv64WorkerCall) (st : Rv64WorkerTraceState),
      Rv64TraceInv st → Rv64TraceInv (rv64WorkerRunTrace st cs) := by
    intro cs
    induction cs with
    | nil => intro st h; exact h
    | cons c rest ih =>
      intro st h
      unfold rv64WorkerRunTrace
      simp only [List.foldl_cons]
      exact ih _ (rv64WorkerTraceStep_preserves_inv st c h)
  have hfin := hfold calls Rv64WorkerTraceState.init hinit
  exact ⟨hfin.1, hfin.2.1⟩

/-- Direct bridge to `Wrela.Core.RelationsAndOwnership.rmq_pg_worker_no_double_write` under
    `[ASSUMED]` RabbitMQ at-least-once duplicates and ambiguous Postgres commit timeouts. -/
theorem rmqPgWorker_core_no_double_write (trace : List DeliveryEvent) :
    let finalSt := rmqPgRunTrace RmqPgState.init trace
    NoDoubleWrite finalSt ∧ CommitBeforeAck finalSt.emittedLog :=
  rmq_pg_worker_no_double_write trace

end V3Proofs.RmqPgWorker
