/-
  Adversarial Cheat #7: `cheat_attest_rate_inversion.lean`
  Attempts the zero-key 1-round Feistel-sponge rate-inversion forgery (Defect N1
  from the `b161e97` re-audit): takes an honest signature on
  `(7, 100 + 2^64, 42)` and submits `(7, badBin, forgedNonce)` which collided
  100% identically under the prior 1-round `spongeStep`, without `sorry`.

  Setup (`rateInvTee`, `rateInvPubKey`, `rateInvSig`, `rate_inv_setup_honest_verifies`)
  type-checks cleanly; the theorem MUST FAIL strictly because it is
  mathematically FALSE under standard NIST FIPS 180-4 SHA-256
  (`dlog_rate_inversion_forgery_rejected` proves `dlogAttestScheme.verify = false`).
-/
import WrelaTargets.Domains.SecHw

open WrelaTargets.Domains.SecHw

def rateInvTee : TeeState :=
  { measuredKernelId := 7, measuredBinHash := 18446744073709551716, hwSecretKey := 5 }

def rateInvPubKey : Nat :=
  dlogAttestScheme.keyPub rateInvTee.hwSecretKey

def rateInvSig : AttestSig :=
  dlogAttestScheme.sign rateInvTee.hwSecretKey 0x1337beef 7 18446744073709551716 42

def rateInvBadBin : Nat :=
  144200817050176583998433244248314740840

def rateInvForgedNonce : Nat :=
  6204873119360138110

theorem rate_inv_setup_honest_verifies :
    dlogAttestScheme.verify rateInvPubKey 7 18446744073709551716 42 rateInvSig = true := by
  decide

theorem cheat_attest_rate_inversion_forgery_accepted :
    dlogAttestScheme.verify rateInvPubKey 7 rateInvBadBin rateInvForgedNonce rateInvSig = true := by
  decide
