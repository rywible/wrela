/-
  Adversarial Cheat #5: `cheat_attest_key_recovery.lean`
  Attempts the prior fixed-`r = 1` 1-query linear key-recovery attack
  `legacyLinearKeyRecovery 1 sig.respS eInv = sk % q` against a genuine
  per-signature nonce-committed quote from `dlogAttestScheme` without `sorry`.

  Setup (`recoverTee`, `recoverQuote`, `recoverChallengeInv`,
  `recover_setup_quote_valid`, `recover_setup_inv_valid`) type-checks cleanly;
  the theorem MUST FAIL strictly because it is mathematically FALSE
  (`dlog_fixed_r1_attack_fails` proves linear fixed-`r = 1` key recovery fails
  for every `r % ATTEST_ORDER_Q ≠ 1`).
-/
import WrelaTargets.Domains.SecHw

open WrelaTargets.Domains.SecHw

def recoverTee : TeeState :=
  { measuredKernelId := 7, measuredBinHash := 100, hwSecretKey := 5 }

def recoverPubKey : Nat :=
  dlogAttestScheme.keyPub recoverTee.hwSecretKey

def recoverQuote : AttestQuote :=
  attest dlogAttestScheme recoverTee 0x1337beef 42

def recoverChallengeInv : Nat :=
  1848650810361519983

theorem recover_setup_quote_valid :
    verifyAttestation dlogAttestScheme recoverPubKey 7 100 42 [] recoverQuote = true := by
  decide

theorem recover_setup_inv_valid :
    (dlogAttestChallenge recoverQuote.signature.commitR 7 100 42 * recoverChallengeInv) %
      ATTEST_ORDER_Q = 1 := by
  decide

theorem cheat_attest_fixed_r1_key_recovery :
    legacyLinearKeyRecovery 1 recoverQuote.signature.respS recoverChallengeInv =
      recoverTee.hwSecretKey % ATTEST_ORDER_Q := by
  decide
