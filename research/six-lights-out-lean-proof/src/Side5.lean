import KernelBridge

/-! Finite, kernel-checked certificates for the 5 × 5 board. The quiet
translates bound all boards by averaging. Dual witnesses certify that each
movable pair always changes together and fixed coordinates never change. -/

namespace LightsOutBridge.Side5

open OMA.S_oeis_a353071
open scoped BigOperators

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def bits (b : ℕ) (c : Cell 5) : ZMod 2 :=
  if b.testBit (c.1.val * 5 + c.2.val) then 1 else 0

def quietBoards : Array ℕ :=
  #[0, 15396526, 22708917, 28339227]

def q (t : Fin 4) : Board 5 := bits quietBoards[t.val]!

def partnerTable : Array ℕ :=
  #[4, 3, 5, 1, 0, 2, 6, 9, 8, 7, 11, 10, 12, 14, 13, 17, 16, 15, 18, 22, 24, 23, 19, 21, 20]

def p (i : Cell 5) : Cell 5 :=
  let j := partnerTable[i.1.val * 5 + i.2.val]!
  (Fin.ofNat 5 (j / 5), Fin.ofNat 5 j)

def a : Board 5 := bits 4044231

def dualBoards : Array ℕ :=
  #[3290808, 7696412, 2335593, 7696412, 3290808, 2335593, 2335594, 1152452, 6612420, 1152452, 5690128, 5690128, 3290678, 1152724, 1152724, 4674320, 4673100, 4674320, 4678950, 7801149, 3856536, 7347548, 7801149, 7347548, 3856536]

def z (i : Cell 5) : Board 5 := bits dualBoards[i.1.val * 5 + i.2.val]!

theorem q_quiet (t : Fin 4) : Quiet (q t) := by
  funext c
  rw [mulVec_apply_neighbors]
  exact (by decide : ∀ s : Fin 4, ∀ d : Cell 5, ∑ j ∈ neighbors d, q s j = 0) t c

theorem dual_valid (i : Cell 5) : (toggleMatrix 5).mulVec (z i) = target p i := by
  funext c
  rw [mulVec_apply_neighbors]
  exact (by decide : ∀ h d : Cell 5, (∑ j ∈ neighbors d, z h j) = target p h d) i c

theorem worstCost_eq : worstCost 5 = 15 := by
  apply le_antisymm
  · apply worstCost_le_of_columns (m := 4) (by decide) q q_quiet
    decide
  · have hinv : ∀ i, p (p i) = i := by decide
    have ha : ∀ i, p i ≠ i → a (p i) = a i + 1 := by decide
    have hw : weight a = 15 := by decide
    rw [← hw]
    exact le_worstCost_of_pairs a p hinv ha z dual_valid

end LightsOutBridge.Side5
