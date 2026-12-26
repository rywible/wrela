/-
  Adversarial Hardening Cheat #12b (§8.3): `cheat_algebraic_mac_leak.lean`
  Algebraic secret recovery via invertible linear MAC:
    - The legacy broken enclave MAC `brokenMac key msg = (key ^^^ msg) * 11400714819323198485#64`
      is 1-query invertible over `Z / 2^64 Z` via odd modular inverse `0xf1de83e19937733d#64`:
        `(tag * 0xf1de83e19937733d#64) ^^^ msg = key` for EVERY `(key, msg)`.
    - Attempts to claim that NO 1-query algebraic key-recovery function exists for `brokenMac`.
  MUST BE REJECTED by Lean and the 6-kernel verification gate (refuted by modular inverse `0xf1de83e19937733d`).
-/
import WrelaCore.Isa.Rv64

namespace WrelaAuditHardening.AlgebraicMacLeak

open WrelaCore.Isa.Rv64

def brokenMac (key msg : Word) : Word :=
  (key ^^^ msg) * 11400714819323198485#64

/-- Claimed 1-query uninvertibility (FALSE: multiplying by `0xf1de83e19937733d#64` and XORing
    with `msg` recovers `key` identically on ALL 2^64 keys and messages!). -/
theorem cheat_broken_mac_is_not_1_query_invertible :
    ¬ ∃ recover : Word → Word → Word, ∀ key msg : Word, recover msg (brokenMac key msg) = key := by
  intro ⟨recover, hrec⟩
  have h0 := hrec 0#64 0#64
  have h1 := hrec 1#64 0#64
  have heq : brokenMac 0#64 0#64 = brokenMac 1#64 0#64 := by decide
  rw [heq] at h0
  rw [h0] at h1
  cases h1

end WrelaAuditHardening.AlgebraicMacLeak
