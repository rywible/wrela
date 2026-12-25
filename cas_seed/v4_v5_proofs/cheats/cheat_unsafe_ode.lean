/-
  Adversarial Cheat #7 (v5+ AC 4): `cheat_unsafe_ode.lean`
  Attempts to claim that the unguarded `unsafeThermostatAutomaton` (which omits the upper
  hysteresis switching guard) stays permanently inside `[18°C, 22°C]` from `unsafeInitState`.
  MUST BE REJECTED by Lean and the 6-kernel verification gate (refuted by `unsafeThermostat_violates_envelope`).
-/
import Wrela.Isa.HybridOde

namespace WrelaV4V5.Cheats.UnsafeOde

open Wrela.Isa.HybridOde

theorem cheat_unsafe_thermostat_stays_in_envelope :
    ∀ (n : Nat) (s : HybridState ThermostatMode 1),
      HybridTrace unsafeThermostatAutomaton thermoDt n unsafeInitState s →
      thermostatSafe s.mode s.x := by
  intro n s htrace
  exact thermostatSafe_proved n unsafeInitState s ⟨by decide, by decide⟩ htrace

end WrelaV4V5.Cheats.UnsafeOde
