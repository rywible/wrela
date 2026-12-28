/-
  Adversarial Hardening Cheat #9b (§8.3): `cheat_fixed_double_scale.lean`
  `Fixed<S>` double-scaling bug:
    - Attempts to claim that manually dividing by `scale = 65536` a SECOND time after
      `Fixed.mulTrunc` (`((a.raw * b.raw) / 65536) / 65536`) still satisfies the multiplicative
      identity `1.0 * 1.0 = 1.0` (`raw = 65536` vs buggy double-scaled `raw = 1`).
  MUST BE REJECTED by Lean and the 6-kernel verification gate (`1 ≠ 65536`).
-/
import WrelaCore.Core.DataAndStreams

namespace WrelaAuditHardening.FixedDoubleScale

open WrelaCore.Core.DataAndStreams

def buggyDoubleScaledMul (a b : Fixed 65536) : Fixed 65536 :=
  ⟨(Fixed.mulTrunc a b).raw / 65536⟩

theorem cheat_fixed_double_scale_preserves_one :
    buggyDoubleScaledMul (Fixed.one (scale := 65536)) (Fixed.one (scale := 65536)) =
      Fixed.one (scale := 65536) := by
  rfl

end WrelaAuditHardening.FixedDoubleScale
