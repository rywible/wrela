import WrelaCore.Grammar
import WrelaCore.Core.Canonical

/-! Differential canonical round-trip parity check, not an admission or a binary correctness proof.
    Run: `lake env lean --run lean/ci/WrelaCI/Roundtrip.lean DIR`
    after exporting canonical fixtures via `WRELA_ROUNDTRIP_FIXTURES` in `canon_roundtrip_tests`. -/

open WrelaCore.Grammar
open WrelaCore.Core.Canonical

private def bytes (p : System.FilePath) : IO (List UInt8) := do
  return (← IO.FS.readBinFile p).data.toList

private def flipByte (bs : List UInt8) (idx : Nat) : List UInt8 :=
  bs.modify idx (fun b => b ^^^ 1)

private def checkCanonical (name : String) (dir : System.FilePath) : IO Nat := do
  let src ← bytes (dir / "spec.wrela")
  let behTlv ← bytes (dir / "behavior.tlv")
  let depTlv ← bytes (dir / "deploy.tlv")
  unless WrelaRoundtripBundle src behTlv depTlv do
    throw (IO.userError s!"{name}: reference canonical source and TLVs rejected")
  -- Comment invariance checks (# and //)
  let withHash := asciiBytes "# differential hash comment\n" ++ src
  let withSlash := asciiBytes "// differential slash comment\n" ++ src
  unless WrelaRoundtripBundle withHash behTlv depTlv do
    throw (IO.userError s!"{name}: rejected after prepending # comment")
  unless WrelaRoundtripBundle withSlash behTlv depTlv do
    throw (IO.userError s!"{name}: rejected after prepending // comment")
  let reject := fun (label : String) (s b d : List UInt8) => do
    if WrelaRoundtripBundle s b d then
      throw (IO.userError s!"{name}: accepted mutated {label}")
  let mut negs := 0
  -- Behavior header mutations: magic (0, 3, 7), tlv_version (8), checker_version (16), kind (24), last byte
  for idx in [0, 3, 7, 8, 16, 24, behTlv.length - 1] do
    reject s!"behavior byte {idx}" src (flipByte behTlv idx) depTlv
    negs := negs + 1
  -- Trailing byte on behavior TLV
  reject "behavior trailing byte" src (behTlv ++ [0]) depTlv
  negs := negs + 1
  -- Source edit & float injection
  reject "source float edit" (asciiBytes "3.14 " ++ src) behTlv depTlv
  negs := negs + 1
  reject "source token edit" (src ++ asciiBytes " ;") behTlv depTlv
  negs := negs + 1
  if !depTlv.isEmpty then
    -- Deploy header & constraint mutations: magic (0, 3), tlv_version (8), checker_version (16), last byte
    for idx in [0, 3, 8, 16, depTlv.length - 1] do
      reject s!"deploy byte {idx}" src behTlv (flipByte depTlv idx)
      negs := negs + 1
    -- Trailing byte on deploy TLV
    reject "deploy trailing byte" src behTlv (depTlv ++ [0])
    negs := negs + 1
    -- Dropped deploy block (empty deploy TLV against source that contains deploy)
    reject "dropped deploy block" src behTlv []
    negs := negs + 1
  return negs

def main (args : List String) : IO Unit := do
  match args with
  | [directory] =>
    let entries ← System.FilePath.readDir directory
    if entries.isEmpty then
      throw (IO.userError s!"expected at least 1 canonical fixture in {directory}")
    let tasks ← entries.mapM fun entry =>
      IO.asTask (prio := .dedicated) do
        checkCanonical entry.fileName entry.path
    let mut negatives := 0
    for task in tasks do
      negatives := negatives + (← IO.ofExcept task.get)
    IO.println s!"Lean WrelaRoundtripBundle: {entries.size} accepted, {negatives} mutations rejected"
  | _ =>
    throw (IO.userError "usage: Roundtrip.lean <fixture-dir>")
