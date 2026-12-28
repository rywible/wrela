import WrelaCore.Grammar
import WrelaCore.Core.CanonicalV4

/-! Differential corpus check, not an admission or a binary correctness proof.
    - Legacy v2/v3 mode: `lake env lean --run lean/ci/WrelaCI/Roundtrip.lean DIR`
      after exporting 41 fixtures via `WRELA_ROUNDTRIP_FIXTURES` in `lex_roundtrip_tests`.
    - Canonical v4 mode: `lake env lean --run lean/ci/WrelaCI/Roundtrip.lean --v4 DIR`
      after exporting v4 fixtures via `WRELA_V4_ROUNDTRIP_FIXTURES` in `canon_v4_roundtrip_tests`. -/

open WrelaCore.Grammar
open WrelaCore.Core.CanonicalV4

private def bytes (p : System.FilePath) : IO (List UInt8) := do
  return (← IO.FS.readBinFile p).data.toList

private def loadFixture (dir : System.FilePath) (defaults : List UInt8) : IO RoundtripInput := do
  let entries ← dir.readDir
  let nVocab := (entries.filter fun e => e.fileName.startsWith "vocab_").size
  let nChild := (entries.filter fun e => e.fileName.endsWith ".alias").size
  unless entries.size == 3 + nVocab + 2 * nChild do
    throw (IO.userError s!"unexpected fixture files in {dir}")
  let vocabs ← (List.range nVocab).mapM fun i => bytes (dir / s!"vocab_{i}.wrela")
  let children ← (List.range nChild).mapM fun i => do
    let alias ← bytes (dir / s!"child_{i}.alias")
    return (sha256Words alias, ← bytes (dir / s!"child_{i}.tlv"))
  return { srcBytes := ← bytes (dir / "spec.wrela"), vocabSrcs := vocabs
           behTlv := ← bytes (dir / "behavior.tlv"), depTlv := ← bytes (dir / "deploy.tlv")
           childTlvs := children, defaults }

/-- Flip the low bit of one word, preserving framing and the rest of the bundle. -/
private def flipWord (bs : List UInt8) (word : Nat) : List UInt8 :=
  bs.modify (word * 8) (fun b => b ^^^ 1)

private def flipByte (bs : List UInt8) (idx : Nat) : List UInt8 :=
  bs.modify idx (fun b => b ^^^ 1)

private def check (name : String) (inp : RoundtripInput) : IO Nat := do
  unless decide inp.valid && WrelaRoundtripBundle inp do
    throw (IO.userError s!"{name}: reference source and TLVs rejected")
  let reject := fun (field : String) (bad : RoundtripInput) => do
    if WrelaRoundtripBundle bad then
      throw (IO.userError s!"{name}: accepted modified {field}")
  for i in [0:7] do
    reject s!"behavior header word {i}" {inp with behTlv := flipWord inp.behTlv i}
  let some beh := unprintBehWire inp.behTlv
    | throw (IO.userError s!"{name}: expected decoded behavior")
  let mut offset := 7
  let mut metadataChecks := 0
  for (field, count, width) in [("secret", beh.header.secretFields.length, 4),
                               ("linear", beh.header.linearTypes.length, 4),
                               ("extern", beh.header.externPorts.length, 5)] do
    let start := (offset + 1) * 8
    let body := inp.behTlv.drop start
    let pre := inp.behTlv.take (offset * 8)
    -- Keep the envelope decodable: rejection must actually bind the list
    -- to the source, not just catch a truncated or oversized count.
    let forge := fun (n : Nat) (rest : List UInt8) =>
      pre ++ encodeU64LE (BitVec.ofNat 64 n) ++ rest
    let bad := if count == 0 then forge 1 (List.replicate (width * 8) 0 ++ body)
               else forge (count - 1) (body.drop (width * 8))
    unless (unprintBehWire bad).isSome do
      throw (IO.userError s!"{name}: invalid {field} mutation framing")
    reject s!"{field} list length" {inp with behTlv := bad}
    metadataChecks := metadataChecks + 1
    for j in [0:count * width] do
      reject s!"{field} list word {j}" {inp with behTlv := flipWord inp.behTlv (offset + 1 + j)}
      metadataChecks := metadataChecks + 1
    offset := offset + 1 + count * width
  for i in [0:8] do
    reject s!"deploy header word {i}" {inp with depTlv := flipWord inp.depTlv i}
  reject "source" {inp with srcBytes := asciiBytes "3.14 " ++ inp.srcBytes}
  reject "behavior suffix" {inp with behTlv := inp.behTlv ++ List.replicate 8 0}
  reject "deploy suffix" {inp with depTlv := inp.depTlv ++ List.replicate 8 0}
  if !inp.childTlvs.isEmpty then
    reject "child hash domain" {inp with defaults := 0 :: inp.defaults}
    reject "missing child" {inp with childTlvs := inp.childTlvs.tail}
    return 20 + metadataChecks
  return 18 + metadataChecks

private def checkV4 (name : String) (dir : System.FilePath) : IO Nat := do
  let src ← bytes (dir / "spec.wrela")
  let behTlv ← bytes (dir / "behavior.tlv")
  let depTlv ← bytes (dir / "deploy.tlv")
  unless WrelaRoundtripV4Bundle src behTlv depTlv do
    throw (IO.userError s!"v4/{name}: reference canonical v4 source and TLVs rejected")
  -- Comment invariance checks (# and //)
  let withHash := asciiBytes "# differential hash comment\n" ++ src
  let withSlash := asciiBytes "// differential slash comment\n" ++ src
  unless WrelaRoundtripV4Bundle withHash behTlv depTlv do
    throw (IO.userError s!"v4/{name}: rejected after prepending # comment")
  unless WrelaRoundtripV4Bundle withSlash behTlv depTlv do
    throw (IO.userError s!"v4/{name}: rejected after prepending // comment")
  let reject := fun (label : String) (s b d : List UInt8) => do
    if WrelaRoundtripV4Bundle s b d then
      throw (IO.userError s!"v4/{name}: accepted mutated {label}")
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
  | ["--v4", directory] =>
    let entries ← System.FilePath.readDir directory
    if entries.isEmpty then
      throw (IO.userError s!"expected at least 1 canonical v4 fixture in {directory}")
    let tasks ← entries.mapM fun entry =>
      IO.asTask (prio := .dedicated) do
        checkV4 entry.fileName entry.path
    let mut negatives := 0
    for task in tasks do
      negatives := negatives + (← IO.ofExcept task.get)
    IO.println s!"Lean WrelaRoundtripV4Bundle: {entries.size} accepted, {negatives} mutations rejected"
  | [directory] =>
    let defaults ← bytes "wrela/defaults.wrela"
    let entries ← System.FilePath.readDir directory
    unless entries.size == 41 do
      throw (IO.userError s!"expected 41 fixtures, got {entries.size}")
    let tasks ← entries.mapM fun entry =>
      IO.asTask (prio := .dedicated) do
        check entry.fileName (← loadFixture entry.path defaults)
    let mut negatives := 0
    for task in tasks do
      negatives := negatives + (← IO.ofExcept task.get)
    IO.println s!"Lean WrelaRoundtripBundle: {entries.size} accepted, {negatives} mutations rejected"
  | _ =>
    throw (IO.userError "usage: Roundtrip.lean [--v4] <fixture-dir>")
