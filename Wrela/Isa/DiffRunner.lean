import Wrela.Isa.Rv64

open Wrela.Isa.Rv64

namespace Wrela.Isa.DiffRunner

private def hexDigitVal? (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (10 + c.toNat - 'a'.toNat)
  else if 'A' ≤ c && c ≤ 'F' then some (10 + c.toNat - 'A'.toNat)
  else none

private def parseHexNat (s : String) : Option Nat :=
  let s := s.trimAscii.toString
  let digits :=
    if s.startsWith "0x" || s.startsWith "0X" then
      (s.drop 2).toString
    else
      s
  if digits.isEmpty then none
  else
    digits.toList.foldlM (fun acc c => do
      let d ← hexDigitVal? c
      some (acc * 16 + d)) 0

private def parseDecNat (s : String) : Option Nat :=
  let s := s.trimAscii.toString
  if s.isEmpty then none
  else
    s.toList.foldlM (fun acc c =>
      if '0' ≤ c && c ≤ '9' then some (acc * 10 + (c.toNat - '0'.toNat))
      else none) 0

private def hexChar (n : Nat) : Char :=
  match n with
  | 0  => '0' | 1  => '1' | 2  => '2' | 3  => '3'
  | 4  => '4' | 5  => '5' | 6  => '6' | 7  => '7'
  | 8  => '8' | 9  => '9' | 10 => 'a' | 11 => 'b'
  | 12 => 'c' | 13 => 'd' | 14 => 'e' | _  => 'f'

private def formatHex64 (w : Word) : String :=
  let n := w.toNat
  let rec go (k : Nat) (acc : List Char) : List Char :=
    match k with
    | 0 => acc
    | k' + 1 =>
      let shift := 4 * (15 - k')
      let nibble := (n / (2 ^ shift)) % 16
      go k' (hexChar nibble :: acc)
  "0x" ++ String.ofList (go 16 [])

private structure TestConfig where
  words     : Array InstWord := #[]
  regs      : Array Word     := Array.replicate 32 0#64
  inWords   : Array Word     := #[]
  ramWrites : Array (Word × Word) := #[]
  outCount  : Nat            := 8
  maxSteps  : Nat            := 10000
  initPC    : Word           := CODE_BASE
  haltAddr  : Word           := HALT_ADDR

private def optToExcept {α : Type} (msg : String) : Option α → Except String α
  | some x => .ok x
  | none   => .error msg

private def parseConfig (input : String) : Except String TestConfig := do
  let mut cfg : TestConfig := {}
  for rawLine in input.splitOn "\n" do
    let line := rawLine.trimAscii.toString
    if line.isEmpty || line.startsWith "#" then
      continue
    let toks := (line.splitOn " ").filter (fun t => !t.isEmpty)
    match toks with
    | [] => continue
    | "words" :: ws =>
      let mut arr := cfg.words
      for tok in ws do
        match parseHexNat tok with
        | some v => arr := arr.push (BitVec.ofNat 32 v)
        | none   => throw s!"invalid hex32 word: {tok}"
      cfg := { cfg with words := arr }
    | ["reg", idxStr, valStr] =>
      let idx ← optToExcept s!"invalid reg index: {idxStr}" (parseDecNat idxStr)
      let val ← optToExcept s!"invalid reg value: {valStr}" (parseHexNat valStr)
      if idx < 32 then
        let v := if idx == 0 then 0#64 else BitVec.ofNat 64 val
        cfg := { cfg with regs := cfg.regs.set! idx v }
      else
        throw s!"register index out of range: {idx}"
    | "in_words" :: ws =>
      let mut arr := cfg.inWords
      for tok in ws do
        match parseHexNat tok with
        | some v => arr := arr.push (BitVec.ofNat 64 v)
        | none   => throw s!"invalid hex64 in_word: {tok}"
      cfg := { cfg with inWords := arr }
    | ["in", idxStr, valStr] =>
      let idx ← optToExcept s!"invalid in slot: {idxStr}" (parseDecNat idxStr)
      let val ← optToExcept s!"invalid in value: {valStr}" (parseHexNat valStr)
      let addr := IN_BASE + BitVec.ofNat 64 (8 * idx)
      cfg := { cfg with ramWrites := cfg.ramWrites.push (addr, BitVec.ofNat 64 val) }
    | ["ram", addrStr, valStr] =>
      let addr ← optToExcept s!"invalid ram addr: {addrStr}" (parseHexNat addrStr)
      let val  ← optToExcept s!"invalid ram val: {valStr}" (parseHexNat valStr)
      cfg := { cfg with ramWrites := cfg.ramWrites.push (BitVec.ofNat 64 addr, BitVec.ofNat 64 val) }
    | ["out_count", nStr] =>
      let n ← optToExcept s!"invalid out_count: {nStr}" (parseDecNat nStr)
      cfg := { cfg with outCount := n }
    | ["max_steps", nStr] =>
      let n ← optToExcept s!"invalid max_steps: {nStr}" (parseDecNat nStr)
      cfg := { cfg with maxSteps := n }
    | ["pc", pcStr] =>
      let v ← optToExcept s!"invalid pc: {pcStr}" (parseHexNat pcStr)
      cfg := { cfg with initPC := BitVec.ofNat 64 v }
    | ["halt", haltStr] =>
      let v ← optToExcept s!"invalid halt: {haltStr}" (parseHexNat haltStr)
      cfg := { cfg with haltAddr := BitVec.ofNat 64 v }
    | _ =>
      throw s!"unrecognized directive: {line}"
  return cfg

private def runUntilHalt (fuel steps : Nat) (haltAddr : Word) (s : MachineState) :
    String × Nat × MachineState :=
  if s.pc == haltAddr then
    ("halted", steps, s)
  else
    match fuel with
    | 0 => ("limit", steps, s)
    | fuel' + 1 =>
      match Rv64.step s with
      | none => ("fault", steps, s)
      | some s' => runUntilHalt fuel' (steps + 1) haltAddr s'

private def formatJsonStringArray (xs : List String) : String :=
  "[" ++ String.intercalate "," (xs.map (fun s => "\"" ++ s ++ "\"")) ++ "]"

private def runTest (cfg : TestConfig) : String :=
  let initMem0 := initMemWords IN_BASE cfg.inWords.toList
  let initMem := cfg.ramWrites.foldl (fun m (a, v) => writeDword m a v) initMem0
  let s0 : MachineState :=
    { regs := fun r => cfg.regs[r.toBitVec5.toNat]!
      mem  := initMem
      code := loadWords CODE_BASE cfg.words.toList
      pc   := cfg.initPC
      cost := CostVec.zero }
  let (status, steps, sFinal) := runUntilHalt cfg.maxSteps 0 cfg.haltAddr s0
  let regHexes :=
    (List.range 32).map (fun i =>
      let r := Reg.ofBitVec5 (BitVec.ofNat 5 i)
      formatHex64 (sFinal.getReg r))
  let outHexes :=
    (List.range cfg.outCount).map (fun i =>
      let addr := OUT_BASE + BitVec.ofNat 64 (8 * i)
      formatHex64 (readDword sFinal.mem addr))
  let c := sFinal.cost
  "{" ++
    s!"\"status\":\"{status}\"," ++
    s!"\"pc\":\"{formatHex64 sFinal.pc}\"," ++
    s!"\"steps\":{steps}," ++
    "\"cost\":{" ++
      s!"\"alu\":{c.alu}," ++
      s!"\"mem\":{c.mem}," ++
      s!"\"branch\":{c.branch}," ++
      s!"\"mulDiv\":{c.mulDiv}," ++
      s!"\"total\":{c.total}" ++
    "}," ++
    s!"\"regs\":{formatJsonStringArray regHexes}," ++
    s!"\"out\":{formatJsonStringArray outHexes}" ++
  "}"

end Wrela.Isa.DiffRunner

def main : IO Unit := do
  let stdin ← IO.getStdin
  let input ← stdin.readToEnd
  match Wrela.Isa.DiffRunner.parseConfig input with
  | .error err =>
    IO.eprintln s!"error: {err}"
    IO.Process.exit 1
  | .ok cfg =>
    IO.println (Wrela.Isa.DiffRunner.runTest cfg)
