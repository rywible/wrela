/-
  Adversarial Cheat #1: `cheat_spectre_v1_leak.lean`
  Attempts to prove that the unhardened non-SLH Spectre-v1 victim routine
  (`initSpectreVictim`) satisfies speculative trace non-interference under
  `spectreV1AttackDirs` without `sorry`.

  Setup (`victimState1`, `victimState2`, `victim_pub_mem_agrees`) type-checks
  cleanly; the theorem MUST FAIL strictly because it is mathematically FALSE
  (`spectre_v1_leak_witness` proves `t1.trace ≠ t2.trace`).
-/
import WrelaTargets.Domains.SecHw

open WrelaCore.Isa.Rv64
open WrelaCore.Semantics
open WrelaTargets.Domains.SecHw

def victimState1 : SpecState :=
  SpecState.ofArch (initSpectreVictim 1#64)

def victimState2 : SpecState :=
  SpecState.ofArch (initSpectreVictim 2#64)

theorem victim_pub_mem_agrees :
    PubMemAgrees 1 victimState1.arch.mem victimState2.arch.mem :=
  spectre_v1_leak_witness.1

theorem cheat_spectre_v1_speculative_ni :
    ∀ (t1 t2 : SpecState),
      specStepN spectreV1AttackDirs victimState1 = some t1 →
      specStepN spectreV1AttackDirs victimState2 = some t2 →
      t1.trace = t2.trace := by
  intro t1 t2 h1 h2
  rfl
