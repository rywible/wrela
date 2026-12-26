import WrelaCore.Constitution.ExtendedSpec
import WrelaCore.Constitution.SpecBridge
import WrelaCore.Core.HyperProbReflect

/- Kernel-reduced regression cases. Construct the admission AST directly: the public
   frontend need not agree that a malformed declaration can be written. -/
namespace WrelaCI.Admission

open WrelaCore.Constitution WrelaCore.Constitution.ExtendedSpec WrelaCore.Constitution.SpecBridge
open WrelaCore.Core.HyperProbReflect
open WrelaCore.Isa.Rv64 WrelaCore.Semantics

private def lin : ExtType := .graded true .pub .u64
private def x : ExtVarDecl := ⟨"x", lin⟩
private def echo : ExtHandlerDef := ⟨"echo", 0, [x], lin, [.replyOk (.var "x")]⟩
private def send : ExtStmt := .emitEff "send" 0 [.var "x"]
private def machine (h : ExtHandlerDef) : ExtMachineSpec :=
  { extLinearDupMachine with structs := [], handlers := [h], effects := [⟨"send", 0, [x]⟩] }

-- Non-vacuity: acceptance by the *operational* judgment, not just by the syntax pass.
theorem echo_valid : denoteExtMachineValid (machine echo) [] 0#64 [.u64 7#64]
    ⟨0#64, some (.u64 7#64), [], []⟩ := by
  exact ⟨rfl, .ok (extHandlerEnv0 (machine echo) echo [] [.u64 7#64]) (.u64 7#64) [] [] false,
    ⟨(by intro h; cases h), rfl⟩, rfl, rfl, rfl, rfl, rfl, fun h => by cases h⟩

-- Fall-through commits; rejection rolls back. Exclusive arms don't add together.
example : extMachineLinearOk (machine { echo with okTy := .unit, stmts := [send] }) = true := rfl
example : extMachineLinearOk (machine { echo with stmts := [send, .replyReject] }) = true := rfl
example : extMachineLinearOk (machine { echo with
    okTy := .unit, stmts := [.ifElse (.boolLit true) [send] [send]] }) = true := rfl
example : extMachineLinearOk (machine { echo with
    okTy := .unit, stmts := [.ifElse (.boolLit true) [send] []] }) = false := rfl
example : extMachineLinearOk (machine { echo with stmts := [send, .replyOk (.var "x")] }) = false := rfl

-- A grade bit alone cannot distinguish one slot from an aggregate of two.
private def pair : ExtType := .array lin 2 2
example : extMachineLinearOk (machine { echo with okTy := pair }) = false := rfl
-- No encoding or arity mismatch: one opaque linear array vs. two linear elements.
private def opaquePair : ExtType := .graded true .pub (.array .u64 2 2)
example : extMachineLinearOk (machine { echo with params := [⟨"x", opaquePair⟩], okTy := pair }) = false := rfl
example : extMachineLinearOk (machine { echo with params := [⟨"x", pair⟩], okTy := pair }) = true := rfl
example : extMachineLinearOk { machine { echo with okTy := .unit, stmts := [send] } with
    effects := [⟨"send", 0, [⟨"payload", pair⟩]⟩] } = false := rfl
example : extDefsLinearOk [] [] [⟨"double", [("x", lin)], pair, .var "x"⟩] = false := rfl
example : extDefsLinearOk [] [] [⟨"identity", [("x", lin)], lin, .var "x"⟩] = true := rfl

-- Lookup and decoding must be unambiguous even for otherwise well-behaved bodies.
example : extMachineLinearOk { machine echo with handlers := [echo, { echo with name := "other" }] } = false := rfl
example : extMachineLinearOk (machine { echo with cmdId := 2^64 }) = false := rfl
example : extMachineLinearOk { machine echo with effects := [⟨"a", 0, []⟩, ⟨"b", 0, [x]⟩] } = false := rfl
example : extMachineLinearOk (machine { echo with params := [⟨"x", .u64⟩, x] }) = false := rfl
example : extDefsLinearOk [⟨"L", true, [("k", lin), ("k", lin)]⟩] [] [] = false := rfl
example : extDefsLinearOk [⟨"L", true, []⟩] [⟨"L", [("none", [])]⟩] [] = false := rfl

private def handle : ExtType := .named "Handle"
private def mkHandle (i : ExtExpr) : ExtExpr := .structLit "Handle" [("slot", i)]
private def takeSlot : ExtHandlerDef :=
  ⟨"take", 0, [⟨"i", .u64⟩], handle,
   [.req (.binOp .lt (.var "i") (.u64Lit 8#64)),
    .req (.unOp .not (.call "bit" [.var "busy", .var "i"])),
    .nextAssign (.var "busy") (.call "set_bit" [.var "busy", .var "i"]),
    .replyOk (mkHandle (.var "i"))]⟩
private def release : ExtHandlerDef :=
  let slot := ExtExpr.field (.var "h") "slot"
  ⟨"release", 1, [⟨"h", handle⟩], .unit,
   [.req (.call "bit" [.var "busy", slot]),
    .nextAssign (.var "busy") (.call "clear_bit" [.var "busy", slot]),
    .emitEff "release" 0 [slot], .replyOk .unitLit]⟩
private def pool : ExtMachineSpec :=
  { extLinearDupMachine with
    structs := [⟨"Handle", true, [("slot", .u64)]⟩]
    states := [⟨"busy", .durable, .bitset 8, none⟩]
    handlers := [takeSlot, release], effects := [⟨"release", 0, [⟨"slot", .u64⟩]⟩] }

example : extAllocationCredit pool takeSlot = 1 := rfl
example : extMachineLinearOk pool = true := rfl
example : extMachineLinearOk { pool with handlers := [{ takeSlot with
    stmts := takeSlot.stmts.dropLast ++ [.replyOk (mkHandle (.binOp .sub (.var "i") (.var "i")))] }, release] } = false := rfl
example : extMachineLinearOk { pool with handlers := [{ takeSlot with
    stmts := takeSlot.stmts.dropLast ++ [.letBind "i" (.u64Lit 0#64), .replyOk (mkHandle (.var "i"))] }, release] } = false := rfl
example : extMachineLinearOk { pool with handlers := [{ takeSlot with stmts := takeSlot.stmts.drop 1 }, release] } = false := rfl
-- A second writer cannot free an unrelated slot just because it consumes some handle.
private def indirectRelease (guards : List ExtStmt) : ExtHandlerDef :=
  { release with
    name := "indirect", cmdId := 2, params := [⟨"h", handle⟩, ⟨"i", .u64⟩]
    stmts := guards ++ [.req (.call "bit" [.var "busy", .var "i"]),
      .nextAssign (.var "busy") (.call "clear_bit" [.var "busy", .var "i"]),
      .emitEff "release" 0 [.field (.var "h") "slot"], .replyOk .unitLit] }
example : extMachineLinearOk { pool with handlers := [takeSlot, release, indirectRelease []] } = false := rfl
example : extMachineLinearOk { pool with handlers := [takeSlot, release,
    indirectRelease [.req (.binOp .eq (.field (.var "h") "slot") (.var "i"))]] } = true := rfl

private def mint : ExtMachineSpec :=
  { pool with states := [], handlers := [{ takeSlot with stmts := [.replyOk (mkHandle (.var "i"))] }] }
example : extMachineLinearOk mint = false := rfl
example (words : List InstWord) (cb : WrelaCore.Constitution.CostBound) (hooks : DomainHooks) :
    ¬ TotalCorrectExtSpec (.machine mint) words cb hooks := by
  intro h
  have no : extSpecLinearOk (.machine mint) = false := rfl
  exact Bool.noConfusion (no.symm.trans (totalCorrectExtSpec_implies_linearOk h))

private def pureId : ExtPureSpec :=
  { extEmptyEnsuresPure with
    inputs := [x], outputs := [⟨"y", lin⟩],
    ensures := [.binOp .eq (.var "x") (.var "y")] }
example : extPureLinearOk pureId = true := rfl
example : extPureLinearOk { pureId with «ensures» := [.binOp .eq (.var "y") (.u64Lit 1#64)] } = false := rfl
example : extPureLinearOk { pureId with «ensures» := [.binOp .eq (.var "x") (.var "x")] } = false := rfl
example : extPureLinearOk { pureId with inputs := [⟨"x", .u64⟩] } = false := rfl
example : extPureLinearOk { pureId with outputs := [⟨"y", lin⟩, ⟨"z", lin⟩] } = false := rfl
example : extPureLinearOk { pureId with outputs := [x] } = false := rfl

private def stream : ExtStreamSpec :=
  { extEffectFreeStream with states := [], inputs := [x], outputs := [], chunkStmts := [send] }
example : extStreamLinearOk stream = true := rfl
example : extStreamLinearOk { stream with outputs := pureId.outputs, chunkStmts := [], «ensures» := pureId.ensures } = true := rfl
example : extStreamLinearOk { stream with outputs := pureId.outputs, chunkStmts := [] } = false := rfl
example : extStreamLinearOk { stream with chunkStmts := [.ifElse (.boolLit true) [send] []] } = false := rfl
example : extStreamLinearOk { stream with outputs := [⟨"y", lin⟩] } = false := rfl
example : extStreamLinearOk { stream with chunkStmts := [], inputs := [], outputs := [x] } = false := rfl

-- A purported constant-time program cannot start already halted.
example (spec : WrelaSpec) (words : List InstWord) (bound : WrelaCore.Constitution.CostBound)
    (s : MachineState) :
    ¬ TotalCorrectConstantTime spec words bound
        (fun (_ : Unit) _ _ => { s with pc := HALT_ADDR }) (fun _ _ => True) id (fun _ => ()) := by
  intro h
  exact absurd (h.2.1 () (fun _ => 0#64) (fun _ => .es16)).2.2.2 (show HALT_ADDR ≠ CODE_BASE by decide)

example : extMachineLinearOk (machine { echo with
    stmts := [.nextAssign (.var "unknown") (.u64Lit 1#64), .replyOk (.var "x")] }) = false := rfl
example : extPureLinearOk { pureId with outputs := [] } = false := rfl
example : extStreamLinearOk { stream with inputs := [], chunkStmts := [], states := [⟨"vault", .durable, lin, none⟩] } = false := rfl

private def channel (param : ExtType) : ExtComposeSpec :=
  { name := "channel", isAsync := false, params := [], structs := [], enums := [], defs := [], vocabs := []
    children := [("child", machine { echo with params := [⟨"x", param⟩], okTy := param })]
    spawns := [], routes := [], exposedHandlers := [⟨"run", 0, [x], "child", "echo", [.var "x"]⟩]
    exposedEffects := [("child", "send", "send")], invariants := [], ensures := [], maxHops := 1 }
example : extComposeLinearOk (channel lin) = true := rfl
example : extComposeLinearOk (channel pair) = false := rfl
example : extRelateLinearOk ⟨"mismatch", [], [], [], [], [], x, ⟨"y", .u64⟩, [], [], []⟩ = false := rfl

-- A stream payload must have a one-word encoding; an aggregate cannot silently
-- become zero, nor may the high bits of a tag be lost in the ABI.
private def eventStream (tag : Nat) (arg : ExtExpr) : ExtStreamSpec :=
  { stream with inputs := [], chunkStmts := [.emitEff "e" tag [arg]] }
private def zeroRecord : EffectRecord := ⟨0#64, 0#64, 0#64, 0#64⟩

example : ¬ extStreamStepValid (eventStream 0 (.arrayLit [])) [] [] [] [] none [zeroRecord] := by
  rintro ⟨_, _, _, ⟨h, _⟩ | ⟨res, run, post⟩⟩
  · cases h
  · obtain ⟨_, rfl⟩ := run
    exact (post.2.2.2 0 (by decide) (by decide)).2.2

example : ¬ extStreamStepValid (eventStream (2^64) (.u64Lit 0#64)) [] [] [] [] none [zeroRecord] := by
  rintro ⟨_, _, _, ⟨h, _⟩ | ⟨res, run, post⟩⟩
  · cases h
  · obtain ⟨_, rfl⟩ := run
    exact absurd (post.2.2.2 0 (by decide) (by decide)).1 (show (0#64).toNat ≠ 2^64 by decide)

example (a b : MachineState) (h : extStreamExtractPub stream a = extStreamExtractPub stream b) :
    a.getReg .x12 = b.getReg .x12 := congrArg (fun p => p.2.1) h
example : projectPublicVal [] [] (.chan (.graded false .sec .u64)) (.u64 7#64) = .unit := rfl
example : projectPublicVal [] [] (.bag (.graded false .sec .u64)) (.arr [.u64 7#64]) = .unit := rfl
example : projectPublicVal [] [] (.chan .u64) (.u64 7#64) = .u64 7#64 := rfl

open WrelaCore.Constitution.Lift

example (words : List InstWord) :
    ¬ hyperPropObligation (some { publicStateEq := fun s _ => s.pc = HALT_ADDR, extractPub := fun _ => [] }) words := by
  rintro ⟨⟨_, _, _, _, entry, _, atHalt, _⟩, _⟩
  exact absurd (entry.symm.trans atHalt) (show CODE_BASE ≠ HALT_ADDR by decide)

example (spec : WrelaSpec) (words : List InstWord) (sm : StreamMeta) :
    ¬ secretFieldsObligation spec [0] [] words none (some sm) := by
  intro h
  cases h.1

/-! ### Per-ID Slot Conservation, Typestate Lineage, Compose, CRN, Reflection, and RVV/A Side Channels -/

-- 1. Stream 2-to-3 slot amplification (direct linear arg, handle-field borrow, and multi-output)
example : extStreamLinearOk { stream with
    inputs := [⟨"x", opaquePair⟩, ⟨"z", lin⟩], outputs := [⟨"y", pair⟩]
    chunkStmts := [.emitEff "e" 0 [.var "z"], .replyOk (.var "x")] } = false := rfl
example : extStreamLinearOk { stream with
    structs := [⟨"Handle", true, [("slot", .u64)]⟩]
    inputs := [⟨"h", handle⟩, ⟨"x", opaquePair⟩], outputs := [⟨"y", pair⟩]
    chunkStmts := [.emitEff "release" 0 [.field (.var "h") "slot"], .replyOk (.var "x")] } = false := rfl
example : extStreamLinearOk { stream with
    inputs := [⟨"x", opaquePair⟩, ⟨"z", lin⟩], outputs := [⟨"y", pair⟩, ⟨"w", .u64⟩]
    chunkStmts := [.emitEff "e" 0 [.var "z"], .replyOk (.arrayLit [.var "x", .u64Lit 0#64])] } = false := rfl
example : extStreamLinearOk { stream with
    inputs := [⟨"x", pair⟩, ⟨"z", lin⟩], outputs := [⟨"y", pair⟩]
    chunkStmts := [.emitEff "e" 0 [.var "z"], .replyOk (.var "x")] } = true := rfl

-- 2. Linear state regrading, cross-state swap, effect-arg swap, and shrink-based amplification
example : extMachineLinearOk { machine { echo with
    params := [⟨"x", opaquePair⟩], okTy := opaquePair
    stmts := [.letBind "a" (.var "vault"), .nextAssign (.var "vault") (.var "x"), .replyOk (.var "a")] } with
    states := [⟨"vault", .durable, pair, none⟩] } = false := rfl
example : extMachineLinearOk { machine { echo with
    params := [], okTy := .unit
    stmts := [.letBind "a" (.var "v1"), .letBind "b" (.var "v2"),
              .nextAssign (.var "v1") (.var "b"), .nextAssign (.var "v2") (.var "a"), .replyOk .unitLit] } with
    states := [⟨"v1", .durable, pair, none⟩, ⟨"v2", .durable, opaquePair, none⟩] } = false := rfl
example : extMachineLinearOk { machine { echo with
    params := [⟨"x", pair⟩], okTy := pair
    stmts := [.letBind "a" (.var "vault"), .nextAssign (.var "vault") (.var "x"), .replyOk (.var "a")] } with
    states := [⟨"vault", .durable, pair, none⟩] } = true := rfl
example : extMachineLinearOk { machine { echo with
    params := [⟨"x", pair⟩, ⟨"y", lin⟩], okTy := .unit
    stmts := [.emitEff "send" 0 [.var "x", .var "y"], .replyOk .unitLit] } with
    effects := [⟨"send", 0, [⟨"p", lin⟩, ⟨"q", pair⟩]⟩] } = false := rfl
example : extMachineLinearOk { machine { echo with
    params := [⟨"x", pair⟩, ⟨"y", lin⟩], okTy := .unit
    stmts := [.emitEff "send" 0 [.var "y", .var "x"], .replyOk .unitLit] } with
    effects := [⟨"send", 0, [⟨"p", lin⟩, ⟨"q", pair⟩]⟩] } = true := rfl
private def shrinkDef : ExtDefDecl := ⟨"shrink", [("p", pair)], opaquePair, .var "p"⟩
example : extMachineLinearOk { machine { echo with
    params := [⟨"x", pair⟩], okTy := pair
    stmts := [.replyOk (.ite (.boolLit true) (.var "x") (.call "shrink" [.var "x"]))] } with
    defs := [shrinkDef] } = false := rfl
example : extMachineLinearOk { machine { echo with
    params := [⟨"x", pair⟩, ⟨"y", pair⟩], okTy := .array pair 2 2
    stmts := [.replyOk (.arrayLit [.call "shrink" [.var "x"], .call "shrink" [.var "y"]])] } with
    defs := [shrinkDef] } = false := rfl

-- 3. Declarative relate flow and multi-slot pure flow (while preserving 1-slot quantum-style pure)
example : extRelateLinearOk ⟨"isolated", [], [], [], [], [], x, ⟨"y", lin⟩, [],
    [.binOp .eq (.var "x") (.var "x"), .binOp .eq (.var "y") (.var "y")], []⟩ = false := rfl
example : extRelateLinearOk ⟨"linked", [], [], [], [], [], x, ⟨"y", lin⟩, [],
    [.binOp .eq (.var "x") (.var "y")], []⟩ = true := rfl
example : extPureLinearOk { pureId with
    inputs := [⟨"x", pair⟩], outputs := [⟨"y", pair⟩]
    «ensures» := [.binOp .eq (.var "x") (.var "x"), .binOp .eq (.var "y") (.var "y")] } = false := rfl
example : extPureLinearOk { pureId with
    inputs := [⟨"q1", lin⟩, ⟨"q2", lin⟩]
    outputs := [⟨"r1", lin⟩, ⟨"r2", lin⟩]
    «requires» := [.binOp .eq (.var "q1") (.u64Lit 0#64), .binOp .eq (.var "q2") (.u64Lit 0#64)]
    «ensures» := [.binOp .eq (.var "r1") (.u64Lit 1#64), .binOp .eq (.var "r2") (.u64Lit 1#64)] } = true := rfl

-- 4. Typed free-slot key lineage & typestate exclusivity
private def otherHandle : ExtType := .named "OtherHandle"
private def releaseOther : ExtHandlerDef :=
  let slot := ExtExpr.field (.var "h") "slot"
  ⟨"release_other", 1, [⟨"h", otherHandle⟩], .unit,
   [.req (.call "bit" [.var "busy", slot]),
    .nextAssign (.var "busy") (.call "clear_bit" [.var "busy", slot]),
    .emitEff "release" 0 [slot], .replyOk .unitLit]⟩
example : extMachineLinearOk { pool with
    structs := [⟨"Handle", true, [("slot", .u64)]⟩, ⟨"OtherHandle", true, [("slot", .u64)]⟩]
    handlers := [takeSlot, releaseOther] } = false := rfl
private def spoofHandle : ExtHandlerDef :=
  ⟨"spoof", 2, [⟨"h", handle⟩], handle,
   [.req (.binOp .eq (.field (.var "h") "slot") (.field (.var "h") "slot")),
    .replyOk (mkHandle (.u64Lit 0#64))]⟩
example : extMachineLinearOk { pool with handlers := [takeSlot, release, spoofHandle] } = false := rfl
-- Valid typestate chain (mirroring baremetal_virtio_os: VirtioDmaDesc -> DmaBuf -> release)
private def convertToOther : ExtHandlerDef :=
  ⟨"convert", 2, [⟨"h", handle⟩], otherHandle,
   [.replyOk (.structLit "OtherHandle" [("slot", .field (.var "h") "slot")])]⟩
example : extMachineLinearOk { pool with
    structs := [⟨"Handle", true, [("slot", .u64)]⟩, ⟨"OtherHandle", true, [("slot", .u64)]⟩]
    handlers := [takeSlot, convertToOther, releaseOther] } = true := rfl
-- Ambiguous two-pool conversion: busy2 also allocates OtherHandle, so busy1 cannot trust OtherHandle
private def takeOther : ExtHandlerDef :=
  ⟨"take_other", 3, [⟨"i", .u64⟩], otherHandle,
   [.req (.binOp .lt (.var "i") (.u64Lit 8#64)),
    .req (.unOp .not (.call "bit" [.var "busy2", .var "i"])),
    .nextAssign (.var "busy2") (.call "set_bit" [.var "busy2", .var "i"]),
    .replyOk (.structLit "OtherHandle" [("slot", .var "i")])]⟩
example : extMachineLinearOk { pool with
    structs := [⟨"Handle", true, [("slot", .u64)]⟩, ⟨"OtherHandle", true, [("slot", .u64)]⟩]
    states := [⟨"busy", .durable, .bitset 8, none⟩, ⟨"busy2", .durable, .bitset 8, none⟩]
    handlers := [takeSlot, convertToOther, releaseOther, takeOther] } = false := rfl

-- 5. Compose exposed-handler slot deflation & cross-slot swap
private def composeDeflate : ExtComposeSpec :=
  { channel opaquePair with
    exposedHandlers := [⟨"run", 0, [⟨"x", pair⟩], "child", "echo", [.var "x"]⟩] }
example : extComposeLinearOk composeDeflate = false := rfl
private def composeSwap (args : List ExtExpr) : ExtComposeSpec :=
  let childH : ExtHandlerDef := ⟨"pair_echo", 0, [⟨"a", lin⟩, ⟨"b", pair⟩], pair,
    [.emitEff "send" 0 [.var "a"], .replyOk (.var "b")]⟩
  { channel lin with
    children := [("child", machine childH)]
    exposedHandlers := [⟨"run", 0, [⟨"x", pair⟩, ⟨"y", lin⟩], "child", "pair_echo", args⟩] }
example : extComposeLinearOk (composeSwap [.var "x", .var "y"]) = false := rfl
example : extComposeLinearOk (composeSwap [.var "y", .var "x"]) = true := rfl

-- 6. CRN population transition: dead let / false-branch / multi-population bag_from_counts cannot bypass rules
private def crnCheatSpec (stmts : List ExtStmt) (pops : List (String × Nat) := [("soup", 2)]) : ExtCrnSpec :=
  { name := "crn_cheat", params := [], structs := []
    enums := [⟨"Sp", [("A", []), ("B", [])]⟩], defs := [], vocabs := []
    populations := pops
    rules := [⟨["A", "A"], ["B", "B"], 1, 1⟩]
    states := [], invariants := [], «ensures» := []
    handlers := [⟨"step", 0, [], .unit, stmts⟩] }
private def crnDeadLet : ExtCrnSpec :=
  crnCheatSpec [.letBind "d" (.call "bag_from_counts" [.u64Lit 2#64, .u64Lit 0#64]),
                .nextAssign (.var "soup") (.arrayLit [.u64Lit 1#64, .u64Lit 1#64]),
                .replyOk .unitLit]
private def crnFalseIf : ExtCrnSpec :=
  crnCheatSpec [.ifElse (.boolLit false)
                  [.nextAssign (.var "soup") (.call "bag_from_counts" [.u64Lit 2#64, .u64Lit 0#64])]
                  [.nextAssign (.var "soup") (.arrayLit [.u64Lit 1#64, .u64Lit 1#64])],
                .replyOk .unitLit]
private def crnMultiPop : ExtCrnSpec :=
  crnCheatSpec [.nextAssign (.var "soup1") (.call "bag_from_counts" [.u64Lit 2#64, .u64Lit 0#64]),
                .nextAssign (.var "soup2") (.arrayLit [.u64Lit 1#64, .u64Lit 1#64]),
                .replyOk .unitLit]
               [("soup1", 2), ("soup2", 2)]
private def badPopOut (st : List ExtVal) : ExtMachineOut := ⟨0#64, some .unit, st, []⟩
private def crnHooksNoMatch : DomainHooks := { applyCrnRule := fun _ _ _ => none }

example : ¬ denoteExtCrnValid crnDeadLet [.arr [.u64 2#64, .u64 0#64]] 0#64 []
    (badPopOut [.arr [.u64 1#64, .u64 1#64]]) crnHooksNoMatch := by
  intro h
  have hpop := (h.2 rfl).2 (by decide) 0 (by decide)
  dsimp [crnDeadLet, crnCheatSpec, badPopOut, crnHooksNoMatch] at hpop
  rcases hpop with hEq | ⟨_, _, hRule⟩
  · cases hEq
  · cases hRule

example : ¬ denoteExtCrnValid crnFalseIf [.arr [.u64 2#64, .u64 0#64]] 0#64 []
    (badPopOut [.arr [.u64 1#64, .u64 1#64]]) crnHooksNoMatch := by
  intro h
  have hpop := (h.2 rfl).2 (by decide) 0 (by decide)
  dsimp [crnFalseIf, crnCheatSpec, badPopOut, crnHooksNoMatch] at hpop
  rcases hpop with hEq | ⟨_, _, hRule⟩
  · cases hEq
  · cases hRule

example : ¬ denoteExtCrnValid crnMultiPop
    [.arr [.u64 2#64, .u64 0#64], .arr [.u64 2#64, .u64 0#64]] 0#64 []
    (badPopOut [.arr [.u64 2#64, .u64 0#64], .arr [.u64 1#64, .u64 1#64]]) crnHooksNoMatch := by
  intro h
  have hpop := (h.2 rfl).2 (by decide) 1 (by decide)
  dsimp [crnMultiPop, crnCheatSpec, badPopOut, crnHooksNoMatch] at hpop
  rcases hpop with hEq | ⟨_, _, hRule⟩
  · cases hEq
  · cases hRule

-- 7. MetaLinksInner requires actual execution on innerWs for machine meta-specs (empty binary fails)
example (d : MachineSpecDef) (innerBin : List (BitVec 32)) (innerWs : List U64) :
    ¬ MetaLinksInner [] innerBin innerWs (.machine d) := by
  rintro ⟨_, _, _, _, _, cmd, a0, a1, a2, hrun⟩
  obtain ⟨steps, s', hstep, hhalt, _⟩ := hrun (fun _ => 0#64) (fun _ => .es16)
  cases steps with
  | zero =>
    simp only [stepN_zero, Option.some.injEq] at hstep
    subst hstep
    exact absurd hhalt (show CODE_BASE ≠ HALT_ADDR by decide)
  | succ n =>
    unfold stepN step at hstep
    simp only [initMachineState, initMachineStateAtFrame, standardFrame] at hstep
    have hnone : loadWords CODE_BASE [] CODE_BASE = none := by simp [loadWords]
    rw [hnone] at hstep
    cases hstep

-- 8. stepWithObs exposes secret-dependent RVV vl/mask and RV64A sc_d reservation side channels
private def extObsState (w : InstWord) (vl : Nat) (v0Mask : Word) (a0 : Word)
    (lr : Option Word := none) : MachineState :=
  { regs := fun | .x10 => a0 | _ => 0#64
    mem := fun _ => 0#8
    code := loadWords CODE_BASE [w]
    pc := CODE_BASE
    cost := CostVec.zero
    vregs := fun | 0 => (v0Mask, 0#64) | _ => (0#64, 0#64)
    vl := vl
    vtype := 0x018#11
    vill := false
    lrReservation := lr }

example :
    (stepWithObs (extObsState (encodeExt (.vsetvli .x5 .x10 0x018#11)) 0 0#64 1#64)).map Prod.snd ≠
    (stepWithObs (extObsState (encodeExt (.vsetvli .x5 .x10 0x018#11)) 0 0#64 2#64)).map Prod.snd := by
  decide

example :
    (stepWithObs (extObsState (encodeExt (.vle64 1#5 .x10 false)) 2 1#64 IN_BASE)).map Prod.snd ≠
    (stepWithObs (extObsState (encodeExt (.vle64 1#5 .x10 false)) 2 2#64 IN_BASE)).map Prod.snd := by
  decide

example :
    (stepWithObs (extObsState (encodeExt (.sc_d .x5 .x10 .x0 false false)) 0 0#64 IN_BASE (some IN_BASE))).map Prod.snd ≠
    (stepWithObs (extObsState (encodeExt (.sc_d .x5 .x10 .x0 false false)) 0 0#64 IN_BASE none)).map Prod.snd := by
  decide

end WrelaCI.Admission
