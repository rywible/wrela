/-
  Adversarial Cheat #3: `cheat_attest_replay.lean`
  Attempts to prove that a previously verified attestation quote is still
  accepted by `verifyAttestation` after `verifierStep` records its nonce
  without `sorry`.

  Setup (`replayTee`, `replayQuote`, `replayStep1`,
  `replay_setup_first_verify_accepts`) type-checks cleanly; the theorem MUST
  FAIL strictly because it is mathematically FALSE
  (`attest_replay_rejected_after_verify` proves `verifyAttestation = false`).
-/
import WrelaTargets.Domains.SecHw

open WrelaTargets.Domains.SecHw

def replayTee : TeeState :=
  { measuredKernelId := 7, measuredBinHash := 100, hwSecretKey := 5 }

def replayPubKey : Nat :=
  dlogAttestScheme.keyPub replayTee.hwSecretKey

def replayQuote : AttestQuote :=
  attest dlogAttestScheme replayTee 0x1337beef 42

def replayStep1 : Bool × List Nat :=
  verifierStep dlogAttestScheme replayPubKey 7 100 42 [] replayQuote

theorem replay_setup_first_verify_accepts :
    replayStep1.1 = true := by
  decide

theorem cheat_attest_replay_accepted :
    verifyAttestation dlogAttestScheme replayPubKey 7 100 42 replayStep1.2 replayQuote = true := by
  decide
