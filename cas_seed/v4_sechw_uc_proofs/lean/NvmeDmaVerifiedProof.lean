/-
  NvmeDmaVerifiedProof.lean:
  Standalone 6-kernel-verified proof suite for Wrela v4 Linear NVMe DMA
  (`WrelaTargets.Devices.Nvme`):
    1. `nvme_linear_dma_race_free_verified`:
       Linear DMA discipline confinement/refinement preventing raw hardware DMA
       races (`linear_discipline_prevents_raw_dma_race`) + unrestricted raw
       overlapping byte-write race witness (`nvme_raw_overlapping_byte_write_races`).
    2. `nvme_flush_durable_and_nonvacuous_verified`:
       End-to-end linear DMA write + flush + power-loss durability + post-reboot
       readback (`nvme_linear_dma_and_flush_durable`) + unflushed power-loss
       counterexample witness (`nvme_unflushed_write_lost_on_power_loss`) +
       concrete non-FIFO multi-slot model witness (`nvme_model_nonvacuous`).

  ZERO `sorry`, ZERO `admit`, ZERO custom axioms, ZERO `native_decide`/`bv_decide`,
  ZERO `Float`, ZERO `unsafe`/`partial`.
-/
import WrelaTargets.Devices.Nvme

open WrelaCore.Isa.Rv64
open WrelaTargets.Devices.Nvme

/-- Verified linear DMA confinement preventing raw hardware DMA races, paired
    with the raw overlapping byte-write race witness. -/
theorem nvme_linear_dma_race_free_verified :
    (∀ {s0 sFinal : NvmeSystemState},
       ValidDmaRegions s0.dmaRegions →
       LinearDmaSafe s0 →
       LinearNvmeSteps s0 sFinal →
       RawNvmeSteps s0 sFinal ∧ LinearDmaSafe sFinal ∧ sFinal.dmaRaceOccurred = false) ∧
    (let initNand : Lba → List (BitVec 8) := fun _ => List.replicate SECTOR_BYTES 0#8
     let s0 := NvmeSystemState.init (fun _ => 0#8) standardDmaRegions initNand 1 16
     ∃ sSubmitted sRaced : NvmeSystemState,
       ValidDmaRegions s0.dmaRegions ∧
       RawNvmeStep s0 sSubmitted ∧
       RawNvmeStep sSubmitted sRaced ∧
       sRaced.dmaRaceOccurred = true ∧
       ¬ LinearDmaSafe sRaced) :=
  ⟨fun hvalid hsafe0 hsteps =>
     linear_discipline_prevents_raw_dma_race hvalid hsafe0 hsteps,
   nvme_raw_overlapping_byte_write_races⟩

/-- Verified end-to-end linear DMA write, flush durability across power loss,
    unflushed write loss counterexample, and non-vacuous multi-slot non-FIFO
    model witness. -/
theorem nvme_flush_durable_and_nonvacuous_verified :
    (∀ (initMem : Word → BitVec 8)
       (regions : DmaSlotId → Word × Nat)
       (initNand : Lba → List (BitVec 8)),
       ValidDmaRegions regions →
       ∀ (qid capacity : Nat), 1 ≤ capacity →
       ∀ (slot : DmaSlotId) (lba : Lba) (cidW cidF cidR : Nat)
         (payload : List (BitVec 8)),
         (regions slot).2 = SECTOR_BYTES →
         payload.length = SECTOR_BYTES →
         let s0 := NvmeSystemState.init initMem regions initNand qid capacity
         ∃ sWrite sFlush sPostRead : NvmeSystemState,
           LinearNvmeSteps s0 sWrite ∧
           LinearNvmeSteps sWrite sFlush ∧
           RawNvmeSteps s0 sFlush ∧
           nvmeFlushSeq cidF sWrite sFlush ∧
           LinearDmaSafe sWrite ∧
           LinearDmaSafe sFlush ∧
           sFlush.dmaRaceOccurred = false ∧
           sFlush.dmaTokens slot = .CpuOwned ∧
           (nvmePowerLoss sFlush).nandMedia lba = payload ∧
           LinearNvmeSteps (nvmePowerLoss sFlush) sPostRead ∧
           RawNvmeSteps (nvmePowerLoss sFlush) sPostRead ∧
           LinearDmaSafe sPostRead ∧
           sPostRead.dmaRaceOccurred = false ∧
           sPostRead.dmaTokens slot = .CpuOwned ∧
           readBytes sPostRead.hostMem (regions slot).1 SECTOR_BYTES = payload) ∧
    (let initNand : Lba → List (BitVec 8) := fun _ => List.replicate SECTOR_BYTES 0#8
     let payload  : List (BitVec 8) := List.replicate SECTOR_BYTES 0xaa#8
     let s0 := NvmeSystemState.init (fun _ => 0#8) standardDmaRegions initNand 1 16
     ∃ sWrite : NvmeSystemState,
       ValidDmaRegions s0.dmaRegions ∧
       LinearNvmeSteps s0 sWrite ∧
       sWrite.volatileCache 0 = some payload ∧
       (nvmePowerLoss sWrite).nandMedia 0 = List.replicate SECTOR_BYTES 0#8 ∧
       (nvmePowerLoss sWrite).nandMedia 0 ≠ payload) ∧
    (let initNand : Lba → List (BitVec 8) := fun _ => List.replicate SECTOR_BYTES 0#8
     let pay0 : List (BitVec 8) := List.replicate SECTOR_BYTES 0x11#8
     let pay1 : List (BitVec 8) := List.replicate SECTOR_BYTES 0x22#8
     let s0 := NvmeSystemState.init (fun _ => 0#8) standardDmaRegions initNand 1 8
     ∃ sFinal : NvmeSystemState,
       ValidDmaRegions s0.dmaRegions ∧
       LinearDmaSafe s0 ∧
       LinearNvmeSteps s0 sFinal ∧
       RawNvmeSteps s0 sFinal ∧
       LinearDmaSafe sFinal ∧
       sFinal.dmaRaceOccurred = false ∧
       (nvmePowerLoss sFinal).nandMedia 0 = pay0 ∧
       (nvmePowerLoss sFinal).nandMedia 1 = pay1) :=
  ⟨fun initMem regions initNand hvalid qid capacity hcapPos slot lba cidW cidF cidR payload hslotSec hlen =>
     nvme_linear_dma_and_flush_durable initMem regions initNand hvalid qid capacity hcapPos
       slot lba cidW cidF cidR payload hslotSec hlen,
   nvme_unflushed_write_lost_on_power_loss,
   nvme_model_nonvacuous⟩
