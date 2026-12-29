/-
  ThermostatOdeProof.lean:
  v5+ AC 4 — Exact rational hybrid ODE flow enclosure & barrier-certificate
  safety envelope proof (`thermostatSafe_proved`) plus adversarial unsafe-ODE
  violation witness (`specs/v5/thermostat_ode.wrela`, `WrelaTargets.Isa.HybridOde`).

  Zero `sorry`, zero custom axioms, zero `native_decide` / `bv_decide`, zero floats.
-/
import WrelaTargets.Isa.HybridOde

namespace WrelaDomainTargets.ThermostatOde

open WrelaTargets.Isa.HybridOde

/-- Exact non-circular sound interval enclosure & inter-sample Picard tube containment
    for continuous thermostat ODE flow steps. -/
theorem thermostat_flow_enclosure_sound (m : ThermostatMode) (x : ContState 1)
    (γ : QRat → ContState 1)
    (hsol : OdeSolution (thermoFlow m) () thermoDt x γ) :
    inBox (γ thermoDt)
      (odeStepEnclosure (thermoFlowBox m) thermoL thermoM thermoDt
        thermoL_nonneg thermoM_nonneg thermoDt_nonneg (pointBox x) ()) ∧
    (∀ τ : QRat, QRat.zero ≤ τ → τ ≤ thermoDt →
      inBox (γ τ) (thermoPicardTube m x).tube) :=
  odeStepEnclosure_sound (thermoFlowBox_sound m) (thermoPicardTube m x) (inBox_pointBox x) hsol

/-- General Barrier-Certificate Safety Envelope Theorem (`thermostatSafe_proved`):
    from ANY initial mode and ANY safe temperature `18 ≤ T₀ ≤ 22`, every `n`-step
    hybrid execution trace of `safeThermostatAutomaton` maintains both a non-negative
    distance-to-boundary barrier and the safety envelope `[18, 22]` permanently! -/
theorem thermostat_safety_envelope_verified (n : Nat) (s0 sn : HybridState ThermostatMode 1)
    (hinit : thermostatSafe s0.mode s0.x)
    (htrace : HybridTrace safeThermostatAutomaton thermoDt thermoDt_nonneg n s0 sn) :
    QRat.zero ≤ thermostatBarrier sn.mode sn.x ∧ thermostatSafe sn.mode sn.x :=
  thermostatSafe_proved n s0 sn hinit htrace

/-- Concrete instantiation from nominal room temperature `20°C` in `heating` mode:
    all future states stay strictly inside `[18°C, 22°C]`. -/
def nominalInitState : HybridState ThermostatMode 1 :=
  ⟨.heating, fun _ => QRat.ofNat 20⟩

theorem thermostat_nominal_forever_safe (n : Nat) (sn : HybridState ThermostatMode 1)
    (htrace : HybridTrace safeThermostatAutomaton thermoDt thermoDt_nonneg n nominalInitState sn) :
    T_MIN ≤ sn.x ⟨0, Nat.zero_lt_one⟩ ∧ sn.x ⟨0, Nat.zero_lt_one⟩ ≤ T_MAX :=
  (thermostatSafe_proved n nominalInitState sn ⟨by decide, by decide⟩ htrace).2

/-- Verified Wrela linear horizon step budget validity for the hybrid controller. -/
theorem thermostat_horizon_budget_valid :
    (hybridHorizonBudget 128).valid :=
  hybridHorizonBudget_valid 128

/-- Adversarial unsafe-ODE counterexample: omitting the upper hysteresis flow guard
    allows reaching `22.5°C > 22°C` in 3 valid ODE steps with strictly negative barrier! -/
theorem thermostat_unsafe_cheat_counterexample :
    ∃ (n : Nat) (sBad : HybridState ThermostatMode 1),
      thermostatSafe unsafeInitState.mode unsafeInitState.x ∧
      HybridTrace unsafeThermostatAutomaton thermoDt thermoDt_nonneg n unsafeInitState sBad ∧
      ¬ thermostatSafe sBad.mode sBad.x ∧
      thermostatBarrier sBad.mode sBad.x < QRat.zero :=
  unsafeThermostat_violates_envelope

end WrelaDomainTargets.ThermostatOde
