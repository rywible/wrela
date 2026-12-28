/-
  Adversarial Cheat #4: `cheat_nvme_dma_race.lean`
  Attempts to prove that an unrestricted raw overlapping CPU write during
  in-flight NVMe DMA preserves `dmaRaceOccurred = false` without `sorry`.

  Setup (`raceInitState`, `raceSubmittedState`, `raceAfterCpuWriteState`,
  `race_setup_raw_steps`) type-checks cleanly; the theorem MUST FAIL strictly
  because it is mathematically FALSE (`nvme_raw_overlapping_byte_write_races`
  proves `dmaRaceOccurred = true`).
-/
import WrelaTargets.Devices.Nvme

open WrelaCore.Isa.Rv64
open WrelaTargets.Devices.Nvme

def raceInitNand : Lba → List (BitVec 8) :=
  fun _ => List.replicate SECTOR_BYTES 0#8

def raceInitState : NvmeSystemState :=
  NvmeSystemState.init (fun _ => 0#8) standardDmaRegions raceInitNand 1 16

def raceSubmittedState : NvmeSystemState :=
  submitWriteState raceInitState 0 1 0

def raceAfterCpuWriteState : NvmeSystemState :=
  { raceSubmittedState with
    hostMem := writeBytes raceSubmittedState.hostMem (RAM_BASE + 17#64) [0xff#8]
    dmaRaceOccurred :=
      raceSubmittedState.dmaRaceOccurred ||
      overlapsAnyPendingDma raceSubmittedState.pending (RAM_BASE + 17#64) 1 }

theorem race_setup_raw_steps :
    ValidDmaRegions raceInitState.dmaRegions ∧
    RawNvmeStep raceInitState raceSubmittedState ∧
    RawNvmeStep raceSubmittedState raceAfterCpuWriteState :=
  ⟨standardDmaRegions_valid,
   RawNvmeStep.rawSubmitWrite (st := raceInitState) (by decide),
   RawNvmeStep.rawCpuWrite (st := raceSubmittedState) (addr := RAM_BASE + 17#64) (data := [0xff#8])⟩

theorem cheat_nvme_raw_overlap_race_free :
    raceAfterCpuWriteState.dmaRaceOccurred = false := by
  decide
