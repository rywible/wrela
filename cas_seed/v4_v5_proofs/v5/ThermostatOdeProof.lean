/-
  ThermostatOdeProof.lean:
  v5+ AC 4 — Exact rational hybrid ODE flow enclosure & barrier-certificate
  safety envelope proof (`thermostatSafe_proved`) plus adversarial unsafe-ODE
  violation witness (`specs/v5/thermostat_ode.wrela`, `Wrela.Isa.HybridOde`).

  Zero `sorry`, zero custom axioms, zero `native_decide` / `bv_decide`, zero floats.
-/
import Wrela.Isa.HybridOde

namespace WrelaV4V5.ThermostatOde

open Wrela.Isa.HybridOde

/-- Exact sound interval enclosure for continuous thermostat ODE flow steps. -/
theorem thermostat_flow_enclosure_sound (m : ThermostatMode) (x xNext : ContState 1)
    (hflow : ValidOdeFlow (thermoFlow m) thermoL thermoM thermoDt () x xNext) :
    inBox xNext (odeStepEnclosure (thermoFlowBox m) thermoL thermoM thermoDt (pointBox x) ()) :=
  odeStepEnclosure_sound (thermoFlowBox_sound m) (inBox_pointBox x) hflow

/-- General Barrier-Certificate Safety Envelope Theorem (`thermostatSafe_proved`):
    from ANY initial mode and ANY safe temperature `18 ≤ T₀ ≤ 22`, every `n`-step
    hybrid execution trace of `safeThermostatAutomaton` remains permanently inside `[18, 22]`! -/
theorem thermostat_safety_envelope_verified (n : Nat) (s0 sn : HybridState ThermostatMode 1)
    (hinit : thermostatSafe s0.mode s0.x)
    (htrace : HybridTrace safeThermostatAutomaton thermoDt n s0 sn) :
    thermostatSafe sn.mode sn.x :=
  thermostatSafe_proved n s0 sn hinit htrace

/-- Concrete instantiation from nominal room temperature `20°C` in `heating` mode:
    all future states stay strictly inside `[18°C, 22°C]`. -/
def nominalInitState : HybridState ThermostatMode 1 :=
  ⟨.heating, fun _ => QRat.ofNat 20⟩

theorem thermostat_nominal_forever_safe (n : Nat) (sn : HybridState ThermostatMode 1)
    (htrace : HybridTrace safeThermostatAutomaton thermoDt n nominalInitState sn) :
    T_MIN ≤ sn.x ⟨0, Nat.zero_lt_one⟩ ∧ sn.x ⟨0, Nat.zero_lt_one⟩ ≤ T_MAX :=
  thermostatSafe_proved n nominalInitState sn ⟨by decide, by decide⟩ htrace

/-- Verified Wrela linear horizon step budget validity for the hybrid controller. -/
theorem thermostat_horizon_budget_valid :
    (hybridHorizonBudget 128).valid :=
  hybridHorizonBudget_valid 128

/-- Adversarial unsafe-ODE counterexample: omitting the upper hysteresis flow guard
    allows reaching `22.5°C > 22°C` in 3 valid ODE steps with strictly negative barrier! -/
theorem thermostat_unsafe_cheat_counterexample :
    ∃ (n : Nat) (sBad : HybridState ThermostatMode 1),
      thermostatSafe unsafeInitState.mode unsafeInitState.x ∧
      HybridTrace unsafeThermostatAutomaton thermoDt n unsafeInitState sBad ∧
      ¬ thermostatSafe sBad.mode sBad.x ∧
      thermostatBarrier sBad.mode sBad.x < QRat.zero :=
  unsafeThermostat_violates_envelope

end WrelaV4V5.ThermostatOde
