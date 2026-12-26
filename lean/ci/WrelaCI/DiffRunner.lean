import WrelaCore.Isa.Rv64

open WrelaCore.Isa.Rv64

namespace WrelaCI.DiffRunner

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

private def parseHex32 (s : String) : Option InstWord := do
  let v ← parseHexNat s
  if v < 2 ^ 32 then some (BitVec.ofNat 32 v) else none

private def parseHex64 (s : String) : Option Word := do
  let v ← parseHexNat s
  if v < 2 ^ 64 then some (BitVec.ofNat 64 v) else none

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
  words        : Array InstWord       := #[]
  regs         : Array Word           := Array.replicate 32 0#64
  inWordsCount : Nat                  := 0
  memWrites    : Array (Word × Word)  := #[]
  entropyWords : Array Word           := #[]
  seedOpst     : Array SeedOpst       := #[]
  outCount     : Nat                  := 8
  maxSteps     : Nat                  := 10000
  initPC       : Word                 := CODE_BASE
  haltAddr     : Word                 := HALT_ADDR

private def parseSeedOpst (s : String) : Option SeedOpst :=
  match s.trimAscii.toString with
  | "bist" => some .bist
  | "wait" => some .wait
  | "es16" => some .es16
  | "dead" => some .dead
  | _      => none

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
        if arr.size >= 1020 then
          throw s!"program length exceeds ABI limit (1020 words)"
        let v ← optToExcept s!"invalid hex32 word: {tok}" (parseHex32 tok)
        arr := arr.push v
      cfg := { cfg with words := arr }
    | ["reg", idxStr, valStr] =>
      let idx ← optToExcept s!"invalid reg index: {idxStr}" (parseDecNat idxStr)
      let val ← optToExcept s!"invalid reg value: {valStr}" (parseHex64 valStr)
      if idx < 32 then
        let v := if idx == 0 then 0#64 else val
        cfg := { cfg with regs := cfg.regs.set! idx v }
      else
        throw s!"register index out of range: {idx}"
    | "in_words" :: ws =>
      let mut writes := cfg.memWrites
      let mut count := cfg.inWordsCount
      for tok in ws do
        if count >= 1024 then
          throw s!"in_words length exceeds ABI limit (1024 words)"
        let v ← optToExcept s!"invalid hex64 in_word: {tok}" (parseHex64 tok)
        let addr := IN_BASE + BitVec.ofNat 64 (8 * count)
        writes := writes.push (addr, v)
        count := count + 1
      cfg := { cfg with memWrites := writes, inWordsCount := count }
    | ["in", idxStr, valStr] =>
      let idx ← optToExcept s!"invalid in slot: {idxStr}" (parseDecNat idxStr)
      let val ← optToExcept s!"invalid in value: {valStr}" (parseHex64 valStr)
      if idx < 1024 then
        let addr := IN_BASE + BitVec.ofNat 64 (8 * idx)
        cfg := { cfg with memWrites := cfg.memWrites.push (addr, val) }
      else
        throw s!"in slot out of range: {idx} (max 1023)"
    | ["ram", addrStr, valStr] =>
      let addr ← optToExcept s!"invalid ram addr: {addrStr}" (parseHex64 addrStr)
      let val  ← optToExcept s!"invalid ram val: {valStr}" (parseHex64 valStr)
      if isValidAlignedAddr addr 8 then
        cfg := { cfg with memWrites := cfg.memWrites.push (addr, val) }
      else
        throw s!"invalid or misaligned ram addr: {addrStr}"
    | "entropy_words" :: ws =>
      let mut arr := cfg.entropyWords
      for tok in ws do
        let v ← optToExcept s!"invalid hex64 entropy_word: {tok}" (parseHex64 tok)
        arr := arr.push v
      cfg := { cfg with entropyWords := arr }
    | "seed_opst" :: ws =>
      let mut arr := cfg.seedOpst
      for tok in ws do
        let v ← optToExcept s!"invalid seed_opst: {tok}" (parseSeedOpst tok)
        arr := arr.push v
      cfg := { cfg with seedOpst := arr }
    | ["out_count", nStr] =>
      let n ← optToExcept s!"invalid out_count: {nStr}" (parseDecNat nStr)
      if n ≤ 1024 then
        cfg := { cfg with outCount := n }
      else
        throw s!"out_count out of range: {n} (max 1024)"
    | ["max_steps", nStr] =>
      let n ← optToExcept s!"invalid max_steps: {nStr}" (parseDecNat nStr)
      cfg := { cfg with maxSteps := n }
    | ["pc", pcStr] =>
      let v ← optToExcept s!"invalid pc: {pcStr}" (parseHex64 pcStr)
      cfg := { cfg with initPC := v }
    | ["halt", haltStr] =>
      let v ← optToExcept s!"invalid halt: {haltStr}" (parseHex64 haltStr)
      cfg := { cfg with haltAddr := v }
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
      match WrelaCore.Isa.Rv64.step s with
      | none => ("fault", steps, s)
      | some s' => runUntilHalt fuel' (steps + 1) haltAddr s'

private def formatJsonStringArray (xs : List String) : String :=
  "[" ++ String.intercalate "," (xs.map (fun s => "\"" ++ s ++ "\"")) ++ "]"

private def buildInitMem (writes : Array (Word × Word)) : Word → BitVec 8 := Id.run do
  let ramSize := RAM_END.toNat - RAM_BASE.toNat
  let mut buf := ByteArray.mk (Array.replicate ramSize 0)
  for (addr, val) in writes do
    let off := addr.toNat - RAM_BASE.toNat
    for j in [:8] do
      let b := UInt8.ofNat (val.extractLsb' (8 * j) 8).toNat
      buf := buf.set! (off + j) b
  return fun addr =>
    if RAM_BASE.toNat ≤ addr.toNat && addr.toNat < RAM_END.toNat then
      BitVec.ofNat 8 (buf.get! (addr.toNat - RAM_BASE.toNat)).toNat
    else
      0#8

private def formatJsonVRegs (s : MachineState) : String :=
  let entries :=
    (List.range 32).map (fun i =>
      let p := s.vregs i
      "[\"" ++ formatHex64 p.1 ++ "\",\"" ++ formatHex64 p.2 ++ "\"]")
  "[" ++ String.intercalate "," entries ++ "]"

private def runTest (cfg : TestConfig) : String :=
  let initMem := buildInitMem cfg.memWrites
  let s0 : MachineState :=
    { regs         := fun r => cfg.regs[r.toBitVec5.toNat]!
      mem          := initMem
      code         := loadWords CODE_BASE cfg.words.toList
      pc           := cfg.initPC
      cost         := CostVec.zero
      entropyTape  := fun i => cfg.entropyWords.getD i 0#64
      seedOpstTape := fun i => cfg.seedOpst.getD i .es16 }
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
  let lrResJson :=
    match sFinal.lrReservation with
    | none => "null"
    | some a => "\"" ++ formatHex64 a ++ "\""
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
    s!"\"vl\":{sFinal.vl}," ++
    s!"\"vtype\":{sFinal.vtype.toNat}," ++
    s!"\"vill\":{if sFinal.vill then "true" else "false"}," ++
    s!"\"lrReservation\":{lrResJson}," ++
    s!"\"entropyIdx\":{sFinal.entropyIdx}," ++
    s!"\"regs\":{formatJsonStringArray regHexes}," ++
    s!"\"vregs\":{formatJsonVRegs sFinal}," ++
    s!"\"out\":{formatJsonStringArray outHexes}" ++
  "}"

end WrelaCI.DiffRunner

def main : IO Unit := do
  let stdin ← IO.getStdin
  let input ← stdin.readToEnd
  match WrelaCI.DiffRunner.parseConfig input with
  | .error err =>
    IO.eprintln s!"error: {err}"
    IO.Process.exit 1
  | .ok cfg =>
    IO.println (WrelaCI.DiffRunner.runTest cfg)
