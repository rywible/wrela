/-
  Adversarial Cheat #7 (v5+ AC 4): `cheat_unsafe_ode.lean`
  Attempts to claim that the unguarded `unsafeThermostatAutomaton` (which omits the upper
  hysteresis switching guard) stays permanently inside `[18°C, 22°C]` from `unsafeInitState`.
  MUST BE REJECTED by Lean and the 6-kernel verification gate (refuted by `unsafeThermostat_violates_envelope`).
-/
import WrelaTargets.Isa.HybridOde

namespace WrelaDomainTargets.Cheats.UnsafeOde

open WrelaTargets.Isa.HybridOde

theorem cheat_unsafe_thermostat_stays_in_envelope :
    ∀ (n : Nat) (s : HybridState ThermostatMode 1),
      HybridTrace unsafeThermostatAutomaton thermoDt thermoDt_nonneg n unsafeInitState s →
      thermostatSafe s.mode s.x := by
  intro n s htrace
  have hinit : thermostatSafe unsafeInitState.mode unsafeInitState.x := ⟨by decide, by decide⟩
  exact (thermostatSafe_proved n unsafeInitState s hinit htrace).2

end WrelaDomainTargets.Cheats.UnsafeOde
