import DilatedWeight
import Minimum
import Kernel4

namespace LightsOutBridge.Lower4

open OMA.S_oeis_a353071

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def witness : ℕ := 0x4978

def lamps : ℕ := 0x7cbb

theorem produces : (toggleMatrix 4).mulVec (maskBoard witness) = maskBoard lamps := by
  funext c
  rw [mulVec_apply_neighbors]
  exact (by decide +kernel : ∀ i : Cell 4,
    ∑ j ∈ neighbors i, maskBoard witness j = maskBoard lamps i) c

private def paddedTable : Array ℕ := #[0x40100400000010000100000004010000000001, 0x40000401004000000000001004010000000400, 0x40100001000000000100401004000000100000, 0x100401004000040000401000000040000000]

private def paddedMasks (i : Fin 4) : ℕ := paddedTable[i.val]!

private theorem heavy : allHeavy (4*4) 7 Kernel4.masks witness = true := by
  apply heavy_of_residues
  have hm : (fun i => dilate (4*4) (Kernel4.masks i)) = paddedMasks := by
    funext i
    exact (by decide +kernel : ∀ j : Fin 4, dilate (4*4) (Kernel4.masks j) = paddedMasks j) i
  rw [hm, show dilate (4*4) witness = 0x100000004000000100001004010040000000 from by decide +kernel]
  decide +kernel

theorem lower : 7 ≤ worstCost 4 :=
  lower_of_packed_witness Kernel4.masks witness (fun q => (Kernel4.complete q).mp) heavy

theorem minimum : witnessCost (maskBoard witness : Board 4) = 7 :=
  witnessCost_eq_of_packed Kernel4.masks witness (fun q => (Kernel4.complete q).mp)
    heavy (by decide +kernel)

#print axioms produces
#print axioms lower
#print axioms minimum

end LightsOutBridge.Lower4
