/-
  WrelaCI.WasmSimdDiffRunner: Differential execution runner for
  `WrelaTargets.Isa.WasmSimd` (`wasm_simd128`).

  Supports:
  1. Single invocation CLI:
       wasm_simd_diff_runner --wasm <path.wasm> --func <name>
         [--arg i32:<val> | --arg i64:<val>]...
         [--init-mem <offset>:<hex>]...
         [--mem-slice <offset>:<len>]
         [--fuel <N>]
  2. High-throughput batch mode (`--batch`):
       Reads tab-separated lines from stdin:
         <wasm_path>\t<func>\t<args_csv>\t<init_mem_csv>\t<mem_slice>\t<fuel>
       and prints one JSON result line per input line.
-/

import WrelaTargets.Isa.WasmSimd

open WrelaTargets.Isa.Wasm
open WrelaTargets.Isa.WasmSimd

namespace WrelaCI.WasmSimdDiffRunner

private def hexDigitVal? (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (10 + c.toNat - 'a'.toNat)
  else if 'A' ≤ c && c ≤ 'F' then some (10 + c.toNat - 'A'.toNat)
  else none

private def hexChar (n : Nat) : Char :=
  match n with
  | 0  => '0' | 1  => '1' | 2  => '2' | 3  => '3'
  | 4  => '4' | 5  => '5' | 6  => '6' | 7  => '7'
  | 8  => '8' | 9  => '9' | 10 => 'a' | 11 => 'b'
  | 12 => 'c' | 13 => 'd' | 14 => 'e' | _  => 'f'

private def parseDecNat (s : String) : Option Nat :=
  let s := s.trimAscii.toString
  if s.isEmpty then none
  else
    s.toList.foldlM (fun acc c =>
      if '0' ≤ c && c ≤ '9' then some (acc * 10 + (c.toNat - '0'.toNat))
      else none) 0

private def parseSignedInt (s : String) : Option Int :=
  let s := s.trimAscii.toString
  if s.startsWith "-" then
    match parseDecNat (s.drop 1).toString with
    | some n => some (-(Int.ofNat n))
    | none => none
  else
    match parseDecNat s with
    | some n => some (Int.ofNat n)
    | none => none

private def parseHexBytes (s : String) : Option (Array UInt8) := Id.run do
  let s := s.trimAscii.toString
  if s.isEmpty then return some #[]
  let cs := s.toList
  if cs.length % 2 != 0 then return none
  let mut out : Array UInt8 := #[]
  let mut rest := cs
  while !rest.isEmpty do
    match rest with
    | c1 :: c2 :: tl =>
      match hexDigitVal? c1, hexDigitVal? c2 with
      | some h1, some h2 =>
        out := out.push (UInt8.ofNat (h1 * 16 + h2))
        rest := tl
      | _, _ => return none
    | _ => return none
  return some out

private def bytesToHex (bs : Array UInt8) : String := Id.run do
  let mut cs : Array Char := Array.mkEmpty (bs.size * 2)
  for b in bs do
    let n := b.toNat
    cs := cs.push (hexChar (n / 16))
    cs := cs.push (hexChar (n % 16))
  return String.ofList cs.toList

private def formatHexWidth (n : Nat) (nibbles : Nat) : String :=
  let rec go (k : Nat) (acc : List Char) : List Char :=
    match k with
    | 0 => acc
    | k' + 1 =>
      let shift := 4 * (nibbles - 1 - k')
      let nibble := (n / (2 ^ shift)) % 16
      go k' (hexChar nibble :: acc)
  "0x" ++ String.ofList (go nibbles [])

private def fnv1a64 (bs : Array UInt8) : BitVec 64 := Id.run do
  let mut h : BitVec 64 := 0xCBF29CE484222325#64
  let prime : BitVec 64 := 0x100000001B3#64
  for b in bs do
    h := (h ^^^ BitVec.ofNat 64 b.toNat) * prime
  return h

private def escapeJson (s : String) : String := Id.run do
  let mut out := ""
  for c in s.toList do
    if c == '"' then out := out ++ "\\\""
    else if c == '\\' then out := out ++ "\\\\"
    else if c == '\n' then out := out ++ "\\n"
    else if c == '\r' then out := out ++ "\\r"
    else if c == '\t' then out := out ++ "\\t"
    else out := out.push c
  return out

private def parseValArg (tok : String) : Except String Val := do
  let parts := tok.splitOn ":"
  match parts with
  | ["i32", vStr] =>
    match parseSignedInt vStr with
    | some v => return .i32 (BitVec.ofInt 32 v)
    | none => throw s!"invalid i32 arg: {tok}"
  | ["i64", vStr] =>
    match parseSignedInt vStr with
    | some v => return .i64 (BitVec.ofInt 64 v)
    | none => throw s!"invalid i64 arg: {tok}"
  | _ => throw s!"expected i32:<val> or i64:<val>, got: {tok}"

private def parseInitMemSpec (tok : String) : Except String (Nat × Array UInt8) := do
  let parts := tok.splitOn ":"
  match parts with
  | [offStr, hexStr] =>
    match parseDecNat offStr, parseHexBytes hexStr with
    | some off, some bs => return (off, bs)
    | _, _ => throw s!"invalid init-mem spec: {tok}"
  | _ => throw s!"expected <offset>:<hex>, got: {tok}"

private def parseSliceSpec (tok : String) : Except String (Nat × Nat) := do
  let parts := tok.splitOn ":"
  match parts with
  | [offStr, lenStr] =>
    match parseDecNat offStr, parseDecNat lenStr with
    | some off, some len => return (off, len)
    | _, _ => throw s!"invalid mem-slice spec: {tok}"
  | _ => throw s!"expected <offset>:<len>, got: {tok}"

private def formatValSimdJson : ValSimd → String
  | .i32 v =>
    "{" ++
      "\"type\":\"i32\"," ++
      s!"\"signed\":\"{v.toInt}\"," ++
      s!"\"unsigned\":\"{v.toNat}\"," ++
      s!"\"hex\":\"{formatHexWidth v.toNat 8}\"" ++
    "}"
  | .i64 v =>
    "{" ++
      "\"type\":\"i64\"," ++
      s!"\"signed\":\"{v.toInt}\"," ++
      s!"\"unsigned\":\"{v.toNat}\"," ++
      s!"\"hex\":\"{formatHexWidth v.toNat 16}\"" ++
    "}"
  | .v128 v =>
    "{" ++
      "\"type\":\"v128\"," ++
      s!"\"unsigned\":\"{v.toNat}\"," ++
      s!"\"hex\":\"{formatHexWidth v.toNat 32}\"" ++
    "}"

private def trapKindStr : TrapKind → String
  | .unreachable => "unreachable"
  | .intDivByZero => "int_div_by_zero"
  | .intOverflow => "int_overflow"
  | .memOutOfBounds => "mem_out_of_bounds"
  | .callStackExhausted => "call_stack_exhausted"
  | .invalidState => "invalid_state"

private def formatSimdCostJson (c : WasmSimdCostVec) : String :=
  "{" ++
    s!"\"alu\":{c.alu}," ++
    s!"\"mem\":{c.mem}," ++
    s!"\"branch\":{c.branch}," ++
    s!"\"mulDiv\":{c.mulDiv}," ++
    s!"\"call\":{c.call}," ++
    s!"\"simd\":{c.simd}," ++
    s!"\"total\":{c.total}" ++
  "}"

private def countMem16Obs (obs : List WasmSimdObsEvent) : Nat :=
  obs.foldl (fun acc ev =>
    match ev with
    | .memLoad16 _ | .memStore16 _ => acc + 1
    | _ => acc) 0

private def extractMemSliceHex (mem : WasmMem) (sliceSpec : Option (Nat × Nat)) : String :=
  match sliceSpec with
  | none => ""
  | some (off, len) =>
    if off + len ≤ mem.bytes.size then
      let sub := mem.bytes.extract off (off + len)
      bytesToHex sub
    else
      ""

private def applyInitMemWrites (mem : WasmMem) (writes : List (Nat × Array UInt8)) : WasmMem := Id.run do
  let mut arr := mem.bytes
  for (off, bs) in writes do
    for i in [:bs.size] do
      if off + i < arr.size then
        arr := arr.set! (off + i) (bs.getD i 0)
  return { mem with bytes := arr }

private structure RunRequest where
  wasmPath  : String := ""
  funcName  : String := ""
  args      : List Val := []
  initMem   : List (Nat × Array UInt8) := []
  memSlice  : Option (Nat × Nat) := none
  fuel      : Nat := 100000

private def runSingle (req : RunRequest) : IO String := do
  let rawBytes ← IO.FS.readBinFile req.wasmPath
  let byteList := rawBytes.toList
  match decodeSimdModule byteList with
  | .error derr =>
    let errStr := escapeJson (reprStr derr)
    return "{" ++
      "\"status\":\"decode_err\"," ++
      "\"results\":[]," ++
      "\"mem_slice_hex\":\"\"," ++
      "\"mem_fnv64\":\"0x0000000000000000\"," ++
      "\"trap_kind\":null," ++
      s!"\"error\":\"{errStr}\"," ++
      s!"\"cost\":{formatSimdCostJson WasmSimdCostVec.zero}," ++
      "\"obs_count\":0," ++
      "\"mem16_obs_count\":0," ++
      "\"roundtrip_ok\":false" ++
    "}"
  | .ok m =>
    let rtOk : Bool :=
      match decodeSimdModule (encodeSimdModule m) with
      | .ok m' => m' == m
      | .error _ => false
    match validateSimdModule m with
    | .error verr =>
      let errStr := escapeJson (reprStr verr)
      return "{" ++
        "\"status\":\"validate_err\"," ++
        "\"results\":[]," ++
        "\"mem_slice_hex\":\"\"," ++
        "\"mem_fnv64\":\"0x0000000000000000\"," ++
        "\"trap_kind\":null," ++
        s!"\"error\":\"{errStr}\"," ++
        s!"\"cost\":{formatSimdCostJson WasmSimdCostVec.zero}," ++
        "\"obs_count\":0," ++
        "\"mem16_obs_count\":0," ++
        s!"\"roundtrip_ok\":{if rtOk then "true" else "false"}" ++
      "}"
    | .ok vm =>
      if req.funcName.isEmpty then
        return "{" ++
          "\"status\":\"ok\"," ++
          "\"results\":[]," ++
          "\"mem_slice_hex\":\"\"," ++
          "\"mem_fnv64\":\"0x0000000000000000\"," ++
          "\"trap_kind\":null," ++
          "\"error\":null," ++
          s!"\"cost\":{formatSimdCostJson WasmSimdCostVec.zero}," ++
          "\"obs_count\":0," ++
          "\"mem16_obs_count\":0," ++
          s!"\"roundtrip_ok\":{if rtOk then "true" else "false"}" ++
        "}"
      else
        let baseMem := WasmMem.forSimdModule vm.mod
        let mem0 := applyInitMemWrites baseMem req.initMem
        match execSimdModuleObs vm.mod req.funcName req.args mem0 req.fuel with
        | .ok vals memFinal cost obs =>
          let resJson := "[" ++ String.intercalate "," (vals.map formatValSimdJson) ++ "]"
          let sliceHex := extractMemSliceHex memFinal req.memSlice
          let memHash := formatHexWidth (fnv1a64 memFinal.bytes).toNat 16
          return "{" ++
            "\"status\":\"ok\"," ++
            s!"\"results\":{resJson}," ++
            s!"\"mem_slice_hex\":\"{sliceHex}\"," ++
            s!"\"mem_fnv64\":\"{memHash}\"," ++
            "\"trap_kind\":null," ++
            "\"error\":null," ++
            s!"\"cost\":{formatSimdCostJson cost}," ++
            s!"\"obs_count\":{obs.length}," ++
            s!"\"mem16_obs_count\":{countMem16Obs obs}," ++
            s!"\"roundtrip_ok\":{if rtOk then "true" else "false"}" ++
          "}"
        | .trap tk memFinal cost obs =>
          let sliceHex := extractMemSliceHex memFinal req.memSlice
          let memHash := formatHexWidth (fnv1a64 memFinal.bytes).toNat 16
          return "{" ++
            "\"status\":\"trap\"," ++
            "\"results\":[]," ++
            s!"\"mem_slice_hex\":\"{sliceHex}\"," ++
            s!"\"mem_fnv64\":\"{memHash}\"," ++
            s!"\"trap_kind\":\"{trapKindStr tk}\"," ++
            "\"error\":null," ++
            s!"\"cost\":{formatSimdCostJson cost}," ++
            s!"\"obs_count\":{obs.length}," ++
            s!"\"mem16_obs_count\":{countMem16Obs obs}," ++
            s!"\"roundtrip_ok\":{if rtOk then "true" else "false"}" ++
          "}"
        | .outOfFuel memFinal cost obs =>
          let sliceHex := extractMemSliceHex memFinal req.memSlice
          let memHash := formatHexWidth (fnv1a64 memFinal.bytes).toNat 16
          return "{" ++
            "\"status\":\"out_of_fuel\"," ++
            "\"results\":[]," ++
            s!"\"mem_slice_hex\":\"{sliceHex}\"," ++
            s!"\"mem_fnv64\":\"{memHash}\"," ++
            "\"trap_kind\":null," ++
            "\"error\":null," ++
            s!"\"cost\":{formatSimdCostJson cost}," ++
            s!"\"obs_count\":{obs.length}," ++
            s!"\"mem16_obs_count\":{countMem16Obs obs}," ++
            s!"\"roundtrip_ok\":{if rtOk then "true" else "false"}" ++
          "}"

private def parseBatchLine (line : String) : Except String RunRequest := do
  let cols := line.splitOn "\t"
  if cols.length < 6 then
    throw s!"batch line requires 6 tab-separated fields, got {cols.length}"
  let wasmPath := cols[0]!.trimAscii.toString
  let funcName := cols[1]!.trimAscii.toString
  let argsField := cols[2]!.trimAscii.toString
  let initField := cols[3]!.trimAscii.toString
  let sliceField := cols[4]!.trimAscii.toString
  let fuelField := cols[5]!.trimAscii.toString
  let args ←
    if argsField.isEmpty then pure []
    else (argsField.splitOn ",").mapM parseValArg
  let initMem ←
    if initField.isEmpty then pure []
    else (initField.splitOn ",").mapM parseInitMemSpec
  let memSlice ←
    if sliceField.isEmpty then pure none
    else do let p ← parseSliceSpec sliceField; pure (some p)
  let fuel ←
    match parseDecNat fuelField with
    | some f => pure f
    | none => throw s!"invalid fuel: {fuelField}"
  return { wasmPath, funcName, args, initMem, memSlice, fuel }

private def parseCliArgs (args : List String) : Except String (Bool × RunRequest) := do
  let rec go (rest : List String) (batch : Bool) (req : RunRequest) :
      Except String (Bool × RunRequest) :=
    match rest with
    | [] => .ok (batch, req)
    | "--batch" :: tl => go tl true req
    | "--wasm" :: p :: tl => go tl batch { req with wasmPath := p }
    | "--func" :: f :: tl => go tl batch { req with funcName := f }
    | "--arg" :: a :: tl => do
      let v ← parseValArg a
      go tl batch { req with args := req.args ++ [v] }
    | "--init-mem" :: spec :: tl => do
      let w ← parseInitMemSpec spec
      go tl batch { req with initMem := req.initMem ++ [w] }
    | "--mem-slice" :: spec :: tl => do
      let s ← parseSliceSpec spec
      go tl batch { req with memSlice := some s }
    | "--fuel" :: fStr :: tl =>
      match parseDecNat fStr with
      | some f => go tl batch { req with fuel := f }
      | none => .error s!"invalid --fuel value: {fStr}"
    | flag :: _ => .error s!"unknown or incomplete CLI flag: {flag}"
  go args false {}

end WrelaCI.WasmSimdDiffRunner

def main (args : List String) : IO Unit := do
  match WrelaCI.WasmSimdDiffRunner.parseCliArgs args with
  | .error err =>
    IO.eprintln s!"error: {err}"
    IO.Process.exit 2
  | .ok (true, _) =>
    let stdin ← IO.getStdin
    let input ← stdin.readToEnd
    for rawLine in input.splitOn "\n" do
      let line := rawLine.trimAscii.toString
      if line.isEmpty then continue
      match WrelaCI.WasmSimdDiffRunner.parseBatchLine line with
      | .error err =>
        IO.eprintln s!"error: {err}"
        IO.Process.exit 2
      | .ok req =>
        let out ← WrelaCI.WasmSimdDiffRunner.runSingle req
        IO.println out
  | .ok (false, req) =>
    if req.wasmPath.isEmpty then
      IO.eprintln "error: --wasm <path> is required (or use --batch)"
      IO.Process.exit 2
    let out ← WrelaCI.WasmSimdDiffRunner.runSingle req
    IO.println out
