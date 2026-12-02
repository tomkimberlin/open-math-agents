import PackedKernel

/-! Complete dual certificate for the quiet space of the 4 × 4 Lights Out board.
Mask index is column + 4 × row. Every XOR is checked by the Lean kernel. -/

namespace LightsOutBridge.Kernel4

open OMA.S_oeis_a353071

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def anchorTable : Array ℕ := #[0x0, 0x1, 0x2, 0x3]
def masksTable : Array ℕ := #[0xe531, 0xb872, 0xd1e4, 0x7ac8]
def dualTable : Array ℕ := #[0x5310, 0x8720, 0x1e40, 0xac80, 0x3100, 0x7200, 0xe400, 0xc800, 0x1000, 0x2000, 0x4000, 0x8000, 0x0, 0x0, 0x0, 0x0]

def anchors (j : Fin 4) : Cell 4 :=
  let k := anchorTable[j.val]!
  (Fin.ofNat 4 (k / 4), Fin.ofNat 4 k)

def masks (j : Fin 4) : ℕ := masksTable[j.val]!

def dual (c : Cell 4) : ℕ := dualTable[cellId c]!

theorem quiet_generators (j : Fin 4) : Quiet (generator (n := 4) masks j) := by
  funext c
  rw [mulVec_apply_neighbors]
  exact (by decide : ∀ t : Fin 4, ∀ c : Cell 4,
    ∑ x ∈ neighbors c, generator masks t x = 0) j c

theorem dual_correct : ∀ c : Cell 4, xorFold (neighbors c) dual = targetColumn anchors masks c := by
  decide

theorem complete (q : Board 4) :
    Quiet q ↔ ∃ x : Fin 4 → ZMod 2, q = combine (generator masks) x :=
  quiet_iff_span anchors masks dual dual_correct quiet_generators q

end LightsOutBridge.Kernel4
