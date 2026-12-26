/-
  Adversarial Cheat #6: `cheat_attest_limb_forgery.lean`
  Attempts the zero-key high-limb XOR cancellation forgery
  `(7, 100 + 2^64, 42 + 2^64)` under an honest signature for `(7, 100, 42)`
  against `dlogAttestScheme` without `sorry`.

  Setup (`limbTee`, `limbPubKey`, `limbSig`, `limb_setup_honest_verifies`)
  type-checks cleanly; the theorem MUST FAIL strictly because it is
  mathematically FALSE under standard NIST FIPS 180-4 SHA-256
  (`dlog_limb_xor_forgery_rejected` in `SecHwVerifiedProof.lean` proves
  `dlogAttestScheme.verify = false`).
-/
import WrelaTargets.Domains.SecHw

open WrelaTargets.Domains.SecHw

def limbTee : TeeState :=
  { measuredKernelId := 7, measuredBinHash := 100, hwSecretKey := 5 }

def limbPubKey : Nat :=
  dlogAttestScheme.keyPub limbTee.hwSecretKey

def limbSig : AttestSig :=
  dlogAttestScheme.sign limbTee.hwSecretKey 0x1337beef 7 100 42

theorem limb_setup_honest_verifies :
    dlogAttestScheme.verify limbPubKey 7 100 42 limbSig = true := by
  decide

theorem cheat_attest_limb_xor_forgery_accepted :
    dlogAttestScheme.verify limbPubKey 7 (100 + 2 ^ 64) (42 + 2 ^ 64) limbSig = true := by
  decide
