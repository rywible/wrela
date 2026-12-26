/-
  WrelaTargets.Devices.Uart16550: Audited NS16550A MMIO UART model for QEMU `virt`
  (`base = 0x10000000`, `THR/RBR = +0`, `LSR = +5` with `THRE` bit 5),
  with DLAB-safe init order (`LCR` first, then `IER` and `FCR`), fallible
  `Option UartBusState` byte transmit (never silently dropping bytes when
  `THRE = false`), linear transmit trace `uartTxTrace`, and proved
  byte-sequence emission and non-UART memory preservation theorems.
-/

import WrelaCore.Isa.Rv64

namespace WrelaTargets.Devices.Uart16550

open WrelaCore.Isa.Rv64

/-! ## NS16550A MMIO Memory Map Constants (QEMU `virt`) -/

def UART0_BASE : Word := 0x10000000#64
def UART0_END  : Word := 0x10000100#64

def UART_OFF_THR : Nat := 0  -- Write: Transmit Holding Register (DLAB=0) / DLL (DLAB=1)
def UART_OFF_RBR : Nat := 0  -- Read:  Receive Buffer Register (DLAB=0) / DLL (DLAB=1)
def UART_OFF_IER : Nat := 1  -- Interrupt Enable Register (DLAB=0) / DLM (DLAB=1)
def UART_OFF_FCR : Nat := 2  -- Write: FIFO Control Register; Read: IIR
def UART_OFF_LCR : Nat := 3  -- Line Control Register (bit 7 = DLAB)
def UART_OFF_MCR : Nat := 4  -- Modem Control Register
def UART_OFF_LSR : Nat := 5  -- Line Status Register (bit 0 = DR, bit 5 = THRE, bit 6 = TEMT)

def UART_LSR_DR   : BitVec 8 := 0x01#8
def UART_LSR_THRE : BitVec 8 := 0x20#8
def UART_LSR_TEMT : BitVec 8 := 0x40#8
def UART_LCR_8N1  : BitVec 8 := 0x03#8
def UART_LCR_DLAB : BitVec 8 := 0x80#8

/-- True iff `addr` falls inside the NS16550A MMIO aperture `[0x10000000, 0x10000100)`. -/
def isUartAddr (addr : Word) : Bool :=
  decide (UART0_BASE.toNat ≤ addr.toNat) && decide (addr.toNat < UART0_END.toNat)

/-- Offset from `UART0_BASE` in bytes. -/
def uartOffset (addr : Word) : Nat :=
  addr.toNat - UART0_BASE.toNat

/-! ## Pure NS16550A MMIO State Machine -/

/-- Pure architectural state of an NS16550A UART with a linear append-only
    transmitted-byte trace `uartTxTrace`. -/
structure Uart16550State where
  ier         : BitVec 8 := 0x00#8
  fcr         : BitVec 8 := 0x00#8
  lcr         : BitVec 8 := UART_LCR_8N1
  mcr         : BitVec 8 := 0x00#8
  dll         : BitVec 8 := 0x00#8
  dlm         : BitVec 8 := 0x00#8
  rxFifo      : List (BitVec 8) := []
  txReady     : Bool := true
  uartTxTrace : List (BitVec 8) := []
  deriving DecidableEq, BEq, Repr

/-- True iff Divisor Latch Access Bit (`LCR[7]`) is currently set. -/
def Uart16550State.dlab (u : Uart16550State) : Bool :=
  (u.lcr &&& UART_LCR_DLAB) != 0#8

/-- Compute the live Line Status Register (`LSR`, offset `+5`) value. -/
def Uart16550State.lsr (u : Uart16550State) : BitVec 8 :=
  let dr : BitVec 8 := if u.rxFifo.isEmpty then 0x00#8 else UART_LSR_DR
  let tx : BitVec 8 := if u.txReady then (UART_LSR_THRE ||| UART_LSR_TEMT) else 0x00#8
  dr ||| tx

/-- Pure MMIO byte read from an offset inside the NS16550A aperture. -/
def uartMmioRead (u : Uart16550State) (addr : Word) : BitVec 8 × Uart16550State :=
  match uartOffset addr with
  | 0 =>
    if u.dlab then
      (u.dll, u)
    else
      match u.rxFifo with
      | [] => (0x00#8, u)
      | b :: rest => (b, { u with rxFifo := rest })
  | 1 =>
    if u.dlab then (u.dlm, u) else (u.ier, u)
  | 2 =>
    -- IIR: bit 0 = 1 indicates no pending interrupt
    (0x01#8, u)
  | 3 => (u.lcr, u)
  | 4 => (u.mcr, u)
  | 5 => (u.lsr, u)
  | _ => (0x00#8, u)

/-- Pure MMIO byte write to an offset inside the NS16550A aperture. -/
def uartMmioWrite (u : Uart16550State) (addr : Word) (v : BitVec 8) : Uart16550State :=
  match uartOffset addr with
  | 0 =>
    if u.dlab then
      { u with dll := v }
    else if u.txReady then
      { u with uartTxTrace := u.uartTxTrace ++ [v] }
    else
      u
  | 1 =>
    if u.dlab then { u with dlm := v } else { u with ier := v }
  | 2 => { u with fcr := v }
  | 3 => { u with lcr := v }
  | 4 => { u with mcr := v }
  | _ => u

/-! ## Bus-Routed Memory + UART System State -/

/-- Physical bus state separating ordinary RAM from the NS16550A MMIO region. -/
structure UartBusState where
  ram  : Word → BitVec 8
  uart : Uart16550State

/-- Bus-routed byte read: accesses to `[UART0_BASE, UART0_END)` hit the UART;
    all other addresses read RAM without altering UART state. -/
def busReadByte (s : UartBusState) (addr : Word) : BitVec 8 × UartBusState :=
  if isUartAddr addr then
    let (v, u') := uartMmioRead s.uart addr
    (v, { s with uart := u' })
  else
    (readByte s.ram addr, s)

/-- Bus-routed byte write: accesses to `[UART0_BASE, UART0_END)` hit the UART
    and leave `ram` untouched; all other addresses update `ram` and leave `uart` untouched. -/
def busWriteByte (s : UartBusState) (addr : Word) (v : BitVec 8) : UartBusState :=
  if isUartAddr addr then
    { s with uart := uartMmioWrite s.uart addr v }
  else
    { s with ram := writeByte s.ram addr v }

/-- Standard bare-metal NS16550A initialization sequence:
    1. Write `LCR = 0x03` (`+3`) FIRST to set 8N1 and clear `DLAB = 0`,
    2. Write `IER = 0x00` (`+1`) with `DLAB = 0` guaranteed (disables IRQs, never writes `DLM`),
    3. Write `FCR = 0x01` (`+2`) to enable FIFOs. -/
def uartInit (s : UartBusState) : UartBusState :=
  let s1 := busWriteByte s  (UART0_BASE + 3#64) UART_LCR_8N1 -- LCR = 0x03 (8N1, DLAB=0) FIRST
  let s2 := busWriteByte s1 (UART0_BASE + 1#64) 0x00#8       -- IER = 0x00 (disable IRQs)
  let s3 := busWriteByte s2 (UART0_BASE + 2#64) 0x01#8       -- FCR = 0x01 (enable FIFO)
  s3

/-- Transmit a single byte via NS16550A: polls `LSR` (`UART0_BASE + 5`) for `THRE` (bit 5).
    Returns `some s'` after writing `b` to `THR` (`UART0_BASE + 0`), or `none` when
    `THRE = false` (never silently dropping a byte!). -/
def uartPutByte (s : UartBusState) (b : BitVec 8) : Option UartBusState :=
  let (lsrVal, s1) := busReadByte s (UART0_BASE + 5#64)
  if (lsrVal &&& UART_LSR_THRE) != 0#8 then
    some (busWriteByte s1 UART0_BASE b)
  else
    none

/-- Transmit a sequence of bytes in order via `uartPutByte`, failing with `none` if any
    byte encounters `THRE = false`. -/
def uartPutBytes (s : UartBusState) : List (BitVec 8) → Option UartBusState
  | [] => some s
  | b :: rest =>
    match uartPutByte s b with
    | none => none
    | some s' => uartPutBytes s' rest

/-- Convert an ASCII string into its list of 8-bit byte values. -/
def asciiBytes (str : String) : List (BitVec 8) :=
  str.toList.map (fun c => BitVec.ofNat 8 c.toNat)

/-! ## Soundness & Isolation Proofs -/

private theorem isUartAddr_base : isUartAddr UART0_BASE = true := by decide
private theorem isUartAddr_off1 : isUartAddr (UART0_BASE + 1#64) = true := by decide
private theorem isUartAddr_off2 : isUartAddr (UART0_BASE + 2#64) = true := by decide
private theorem isUartAddr_off3 : isUartAddr (UART0_BASE + 3#64) = true := by decide
private theorem isUartAddr_off5 : isUartAddr (UART0_BASE + 5#64) = true := by decide

private theorem uartOffset_base : uartOffset UART0_BASE = 0 := by decide
private theorem uartOffset_off1 : uartOffset (UART0_BASE + 1#64) = 1 := by decide
private theorem uartOffset_off2 : uartOffset (UART0_BASE + 2#64) = 2 := by decide
private theorem uartOffset_off3 : uartOffset (UART0_BASE + 3#64) = 3 := by decide
private theorem uartOffset_off5 : uartOffset (UART0_BASE + 5#64) = 5 := by decide

private theorem lsr_thre_when_ready (u : Uart16550State) (hr : u.txReady = true) :
    ((u.lsr &&& UART_LSR_THRE) != 0#8) = true := by
  unfold Uart16550State.lsr
  rw [hr]
  cases u.rxFifo.isEmpty <;> decide

private theorem lsr_thre_when_not_ready (u : Uart16550State) (hr : u.txReady = false) :
    ((u.lsr &&& UART_LSR_THRE) != 0#8) = false := by
  unfold Uart16550State.lsr
  rw [hr]
  cases u.rxFifo.isEmpty <;> decide

/-- Writing to any non-UART address leaves the UART state and `uartTxTrace` invariant. -/
theorem busWriteByte_nonUart_preserves_uart (s : UartBusState) (addr : Word) (v : BitVec 8)
    (h : isUartAddr addr = false) :
    (busWriteByte s addr v).uart = s.uart := by
  simp [busWriteByte, h]

/-- Writing to any UART MMIO address leaves all non-UART RAM untouched. -/
theorem busWriteByte_uart_preserves_ram (s : UartBusState) (addr : Word) (v : BitVec 8)
    (h : isUartAddr addr = true) :
    (busWriteByte s addr v).ram = s.ram := by
  simp [busWriteByte, h]

/-- `uartInit` writes `LCR = 0x03` first (clearing `DLAB` regardless of prior state),
    then guarantees `IER = 0x00` and `FCR = 0x01`, while preserving `txReady`,
    `uartTxTrace`, and all non-UART RAM. -/
theorem uartInit_spec (s : UartBusState) :
    (uartInit s).uart.dlab = false ∧
    (uartInit s).uart.lcr = UART_LCR_8N1 ∧
    (uartInit s).uart.ier = 0x00#8 ∧
    (uartInit s).uart.fcr = 0x01#8 ∧
    (uartInit s).uart.txReady = s.uart.txReady ∧
    (uartInit s).uart.uartTxTrace = s.uart.uartTxTrace ∧
    (uartInit s).ram = s.ram := by
  unfold uartInit busWriteByte uartMmioWrite
  simp only [isUartAddr_off1, isUartAddr_off2, isUartAddr_off3,
             uartOffset_off1, uartOffset_off2, uartOffset_off3, ↓reduceIte]
  simp [Uart16550State.dlab, UART_LCR_8N1, UART_LCR_DLAB]

/-- When `THRE = false` (`txReady = false`), `uartPutByte` returns `none` rather than
    silently dropping the byte. -/
theorem uartPutByte_none_when_not_ready (s : UartBusState) (b : BitVec 8)
    (hnot : s.uart.txReady = false) :
    uartPutByte s b = none := by
  have hthre := lsr_thre_when_not_ready s.uart hnot
  unfold uartPutByte busReadByte uartMmioRead
  simp only [isUartAddr_off5, uartOffset_off5, ↓reduceIte, hthre, Bool.false_eq_true]

/-- Single-byte transmission theorem: when `txReady = true` and `dlab = false`,
    `uartPutByte s b` succeeds with `some s'`, appends `b` to `uartTxTrace`, preserves
    readiness and `DLAB = 0`, and leaves non-UART RAM completely unchanged. -/
theorem uartPutByte_spec (s : UartBusState) (b : BitVec 8)
    (hready : s.uart.txReady = true) (hdlab : s.uart.dlab = false) :
    ∃ s', uartPutByte s b = some s' ∧
      s'.uart.uartTxTrace = s.uart.uartTxTrace ++ [b] ∧
      s'.uart.txReady = true ∧
      s'.uart.dlab = false ∧
      s'.ram = s.ram := by
  have hthre := lsr_thre_when_ready s.uart hready
  unfold uartPutByte busReadByte busWriteByte uartMmioRead uartMmioWrite
  simp only [isUartAddr_off5, isUartAddr_base, uartOffset_off5, uartOffset_base, ↓reduceIte]
  simp only [hthre, ↓reduceIte, hdlab, Bool.false_eq_true, hready]
  refine ⟨_, rfl, rfl, rfl, ?_, rfl⟩
  simpa [Uart16550State.dlab] using hdlab

/-- Sequential composition of `uartPutBytes` over concatenated byte lists. -/
theorem uartPutBytes_append (s : UartBusState) (bs1 bs2 : List (BitVec 8)) :
    uartPutBytes s (bs1 ++ bs2) =
      match uartPutBytes s bs1 with
      | none => none
      | some s1 => uartPutBytes s1 bs2 := by
  induction bs1 generalizing s with
  | nil => rfl
  | cons b rest ih =>
    simp only [List.cons_append, uartPutBytes]
    cases uartPutByte s b with
    | none => rfl
    | some s' => exact ih s'

/-- Byte-sequence transmission theorem: transmitting any byte list `bs` via `uartPutBytes`
    when `txReady = true` and `dlab = false` succeeds with `some s'`, emits the exact
    byte sequence `bs` onto `uartTxTrace`, and leaves all non-UART memory unchanged. -/
theorem uartPutBytes_emits_exact_trace (s : UartBusState) (bs : List (BitVec 8))
    (hready : s.uart.txReady = true) (hdlab : s.uart.dlab = false) :
    ∃ s', uartPutBytes s bs = some s' ∧
      s'.uart.uartTxTrace = s.uart.uartTxTrace ++ bs ∧
      s'.uart.txReady = true ∧
      s'.uart.dlab = false ∧
      s'.ram = s.ram := by
  induction bs generalizing s with
  | nil =>
    exact ⟨s, rfl, by simp, hready, hdlab, rfl⟩
  | cons b rest ih =>
    obtain ⟨s1, hput, htrace1, hready1, hdlab1, hram1⟩ := uartPutByte_spec s b hready hdlab
    obtain ⟨s2, hrest, htrace2, hready2, hdlab2, hram2⟩ := ih s1 hready1 hdlab1
    refine ⟨s2, ?_, ?_, hready2, hdlab2, by rw [hram2, hram1]⟩
    · simp only [uartPutBytes, hput, hrest]
    · rw [htrace2, htrace1, List.append_assoc]; rfl

/-- Starting from a freshly initialized UART with an empty trace, `uartPutBytes` succeeds
    and emits the exact ASCII bytes of `msg` with zero modification to non-UART memory. -/
theorem uartPutBytes_ascii_exact (ram : Word → BitVec 8) (msg : String) :
    let s0 : UartBusState := uartInit { ram := ram, uart := {} }
    ∃ s1, uartPutBytes s0 (asciiBytes msg) = some s1 ∧
      s1.uart.uartTxTrace = asciiBytes msg ∧
      s1.uart.ier = 0x00#8 ∧
      s1.ram = ram := by
  dsimp only
  have ⟨hdlab, _, hier, _, hready, htrace, hram⟩ := uartInit_spec { ram := ram, uart := {} }
  obtain ⟨s1, hput, ht2, _, _, hr2⟩ :=
    uartPutBytes_emits_exact_trace (uartInit { ram := ram, uart := {} }) (asciiBytes msg) hready hdlab
  have hierPres : ∀ (st : UartBusState) (bs : List (BitVec 8)) (st' : UartBusState),
      uartPutBytes st bs = some st' → st'.uart.ier = st.uart.ier := by
    intro st bs
    induction bs generalizing st with
    | nil => intro st' h; cases h; rfl
    | cons b rest ih =>
      intro st' h
      simp only [uartPutBytes] at h
      cases hp : uartPutByte st b with
      | none => rw [hp] at h; cases h
      | some st1 =>
        rw [hp] at h
        have h1 : st1.uart.ier = st.uart.ier := by
          unfold uartPutByte busReadByte busWriteByte uartMmioRead uartMmioWrite at hp
          simp only [isUartAddr_off5, isUartAddr_base, uartOffset_off5, uartOffset_base, ↓reduceIte] at hp
          split at hp
          · cases hp
            cases st.uart.dlab <;> cases st.uart.txReady <;> rfl
          · cases hp
        exact (ih st1 st' h).trans h1
  refine ⟨s1, hput, ?_, (hierPres _ _ _ hput).trans hier, by rw [hr2, hram]⟩
  rw [ht2, htrace]
  rfl

end WrelaTargets.Devices.Uart16550
