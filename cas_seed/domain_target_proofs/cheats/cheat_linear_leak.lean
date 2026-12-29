/-
  Adversarial Cheat #2 (v4 AC 3): `cheat_linear_leak.lean`
  Attempts to prove that dropping a single-use linear DMA handle (`Qty.one`) UNUSED (`[]`)
  satisfies `WrelaCore.Core.RelationsAndOwnership.LinearUsageOk`.
  MUST BE REJECTED by Lean and the 6-kernel verification gate (refuted by `linear_leak_rejected`).
-/
import WrelaCore.Core.RelationsAndOwnership

namespace WrelaDomainTargets.Cheats.LinearLeak

open WrelaCore.Core.RelationsAndOwnership

theorem cheat_linear_leak_accepted :
    LinearUsageOk [(0, { base := .handle, qty := .one, sec := .pub })] [] .pub := by
  exact linear_single_use_ok 0 .handle .pub .pub trivial

end WrelaDomainTargets.Cheats.LinearLeak
