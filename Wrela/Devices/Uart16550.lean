/-
  Wrela.Devices.Uart16550: Audited NS16550A MMIO UART model for QEMU `virt`
  (`base = 0x10000000`, `THR/RBR = +0`, `LSR = +5` with `THRE` bit 5),
  with linear transmit trace `uartTxTrace` and proved byte-sequence emission
  and non-UART memory preservation theorems.
-/

import Wrela.Isa.Rv64Priv

namespace Wrela.Devices.Uart16550

open Wrela.Isa.Rv64
open Wrela.Isa.Rv64Priv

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

/-- Standard bare-metal NS16550A initialization sequence (8N1, DLAB=0, FIFOs enabled, IRQs off). -/
def uartInit (s : UartBusState) : UartBusState :=
  let s1 := busWriteByte s  (UART0_BASE + 1#64) 0x00#8      -- IER = 0 (disable IRQs)
  let s2 := busWriteByte s1 (UART0_BASE + 3#64) UART_LCR_8N1 -- LCR = 0x03 (8N1, DLAB=0)
  let s3 := busWriteByte s2 (UART0_BASE + 2#64) 0x01#8      -- FCR = 0x01 (enable FIFO)
  s3

/-- Transmit a single byte via NS16550A: polls `LSR` (`UART0_BASE + 5`) for `THRE` (bit 5)
    and writes `b` to `THR` (`UART0_BASE + 0`). -/
def uartPutByte (s : UartBusState) (b : BitVec 8) : UartBusState :=
  let (lsrVal, s1) := busReadByte s (UART0_BASE + 5#64)
  if (lsrVal &&& UART_LSR_THRE) != 0#8 then
    busWriteByte s1 UART0_BASE b
  else
    s1

/-- Transmit a sequence of bytes in order via `uartPutByte`. -/
def uartPutBytes (s : UartBusState) (bs : List (BitVec 8)) : UartBusState :=
  bs.foldl uartPutByte s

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

/-- `uartInit` clears DLAB (8N1), preserves `txReady` and `uartTxTrace`, and never modifies RAM. -/
theorem uartInit_spec (s : UartBusState) :
    (uartInit s).uart.dlab = false ∧
    (uartInit s).uart.txReady = s.uart.txReady ∧
    (uartInit s).uart.uartTxTrace = s.uart.uartTxTrace ∧
    (uartInit s).ram = s.ram := by
  unfold uartInit busWriteByte uartMmioWrite
  simp only [isUartAddr_off1, isUartAddr_off2, isUartAddr_off3,
             uartOffset_off1, uartOffset_off2, uartOffset_off3, ↓reduceIte]
  cases s.uart.dlab <;> simp [Uart16550State.dlab, UART_LCR_8N1, UART_LCR_DLAB]

/-- Single-byte transmission theorem: when `txReady = true` and `dlab = false`,
    `uartPutByte s b` appends `b` to `uartTxTrace`, preserves readiness and DLAB=0,
    and leaves non-UART RAM completely unchanged. -/
theorem uartPutByte_spec (s : UartBusState) (b : BitVec 8)
    (hready : s.uart.txReady = true) (hdlab : s.uart.dlab = false) :
    (uartPutByte s b).uart.uartTxTrace = s.uart.uartTxTrace ++ [b] ∧
    (uartPutByte s b).uart.txReady = true ∧
    (uartPutByte s b).uart.dlab = false ∧
    (uartPutByte s b).ram = s.ram := by
  have hthre := lsr_thre_when_ready s.uart hready
  unfold uartPutByte busReadByte busWriteByte uartMmioRead uartMmioWrite
  simp only [isUartAddr_off5, isUartAddr_base, uartOffset_off5, uartOffset_base, ↓reduceIte]
  simp only [hthre, ↓reduceIte, hdlab, Bool.false_eq_true, hready]
  refine ⟨trivial, trivial, ?_, trivial⟩
  simpa [Uart16550State.dlab] using hdlab

/-- Byte-sequence transmission theorem: transmitting any byte list `bs` via `uartPutBytes`
    emits the exact byte sequence `bs` onto `uartTxTrace` and leaves all non-UART memory
    completely unchanged. -/
theorem uartPutBytes_emits_exact_trace (s : UartBusState) (bs : List (BitVec 8))
    (hready : s.uart.txReady = true) (hdlab : s.uart.dlab = false) :
    (uartPutBytes s bs).uart.uartTxTrace = s.uart.uartTxTrace ++ bs ∧
    (uartPutBytes s bs).uart.txReady = true ∧
    (uartPutBytes s bs).uart.dlab = false ∧
    (uartPutBytes s bs).ram = s.ram := by
  induction bs generalizing s with
  | nil =>
    simp [uartPutBytes, hready, hdlab]
  | cons b rest ih =>
    unfold uartPutBytes at *
    simp only [List.foldl_cons]
    have ⟨htrace1, hready1, hdlab1, hram1⟩ := uartPutByte_spec s b hready hdlab
    have ⟨htrace2, hready2, hdlab2, hram2⟩ := ih (uartPutByte s b) hready1 hdlab1
    refine ⟨?_, hready2, hdlab2, by rw [hram2, hram1]⟩
    rw [htrace2, htrace1, List.append_assoc]
    rfl

/-- Starting from a freshly initialized UART with an empty trace, `uartPutBytes` emits
    the exact ASCII bytes of `msg` with zero modification to non-UART memory. -/
theorem uartPutBytes_ascii_exact (ram : Word → BitVec 8) (msg : String) :
    let s0 : UartBusState := uartInit { ram := ram, uart := {} }
    let s1 : UartBusState := uartPutBytes s0 (asciiBytes msg)
    s1.uart.uartTxTrace = asciiBytes msg ∧ s1.ram = ram := by
  dsimp only
  have ⟨hdlab, hready, htrace, hram⟩ := uartInit_spec { ram := ram, uart := {} }
  have ⟨ht2, _, _, hr2⟩ := uartPutBytes_emits_exact_trace
    (uartInit { ram := ram, uart := {} }) (asciiBytes msg) hready hdlab
  refine ⟨?_, by rw [hr2, hram]⟩
  rw [ht2, htrace]
  rfl

end Wrela.Devices.Uart16550
