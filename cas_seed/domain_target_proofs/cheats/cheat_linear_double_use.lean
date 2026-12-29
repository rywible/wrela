/-
  Adversarial Cheat #1 (v4 AC 3): `cheat_linear_double_use.lean`
  Attempts to prove that consuming a single-use linear DMA handle (`Qty.one`) TWICE
  satisfies `WrelaCore.Core.RelationsAndOwnership.LinearUsageOk`.
  MUST BE REJECTED by Lean and the 6-kernel verification gate (refuted by `linear_double_use_rejected`).
-/
import WrelaCore.Core.RelationsAndOwnership

namespace WrelaDomainTargets.Cheats.LinearDoubleUse

open WrelaCore.Core.RelationsAndOwnership

theorem cheat_linear_double_use_accepted :
    LinearUsageOk [(0, { base := .handle, qty := .one, sec := .pub })] [0, 0] .pub := by
  exact linear_single_use_ok 0 .handle .pub .pub trivial

end WrelaDomainTargets.Cheats.LinearDoubleUse
