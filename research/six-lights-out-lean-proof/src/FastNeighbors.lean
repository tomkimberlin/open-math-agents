import PackedKernel

namespace LightsOutBridge

open OMA.S_oeis_a353071

/-- Four singleton or empty sets for the valid directed neighbors. -/
def shiftedCell {n : ℕ} (a b : ℤ) : Finset (Cell n) :=
  if ha : 0 ≤ a ∧ a < n then if hb : 0 ≤ b ∧ b < n then
    {(⟨a.toNat, by omega⟩, ⟨b.toNat, by omega⟩)} else ∅ else ∅

theorem mem_shiftedCell {n : ℕ} (a b : ℤ) (j : Cell n) :
    j ∈ shiftedCell a b ↔ (j.1.val : ℤ) = a ∧ (j.2.val : ℤ) = b := by
  obtain ⟨⟨x,hx⟩,⟨y,hy⟩⟩ := j
  simp only [shiftedCell]
  split_ifs <;> simp_all [Fin.ext_iff] <;> omega

/-- A cheap evaluator, with out-of-bounds sites equal to zero. -/
def padded {n : ℕ} (b : Cell n → ℕ) (r s : ℤ) : ℕ :=
  if hr : 0 ≤ r ∧ r < n then if hs : 0 ≤ s ∧ s < n then
    b (⟨r.toNat, by omega⟩, ⟨s.toNat, by omega⟩) else 0 else 0

theorem xor_shifted {n : ℕ} (b : Cell n → ℕ) (a d : ℤ) :
    xorFold (shiftedCell a d) b = padded b a d := by
  unfold shiftedCell padded
  split_ifs <;> simp [xorFold]

def fastXor {n : ℕ} (b : Cell n → ℕ) (c : Cell n) : ℕ :=
  let r : ℤ := c.1.val
  let s : ℤ := c.2.val
  b c ^^^ padded b (r-1) s ^^^ padded b (r+1) s ^^^ padded b r (s-1) ^^^ padded b r (s+1)

theorem fold_union_xor {ι : Type*} [DecidableEq ι] {s t : Finset ι} (h : Disjoint s t) (b : ι → ℕ) :
    xorFold (s ∪ t) b = xorFold s b ^^^ xorFold t b := by
  apply Nat.eq_of_testBit_eq
  intro i
  have hbit : bitAt (xorFold (s ∪ t) b) i = bitAt (xorFold s b ^^^ xorFold t b) i := by
    simp only [bitAt_xor, bitAt_fold, Finset.sum_union h]
  have hinj : ∀ x y : Bool, (if x then (1 : ZMod 2) else 0) = (if y then 1 else 0) → x = y := by decide
  exact hinj _ _ hbit

theorem xor_neighbors_fast {n : ℕ} (b : Cell n → ℕ) (c : Cell n) :
    xorFold (neighbors c) b = fastXor b c := by
  let r : ℤ := c.1.val
  let s : ℤ := c.2.val
  have sets : neighbors c = {c} ∪ shiftedCell (r-1) s ∪ shiftedCell (r+1) s ∪
      shiftedCell r (s-1) ∪ shiftedCell r (s+1) := by
    ext x
    simp only [mem_neighbors, Finset.mem_union, Finset.mem_singleton, mem_shiftedCell,
      Prod.ext_iff, Fin.ext_iff, Nat.dist, r, s]
    omega
  rw [sets]
  repeat' rw [fold_union_xor]
  · simp only [xor_shifted]
    simp [fastXor, xorFold, r, s]
  all_goals
    rw [Finset.disjoint_left]
    intro x hx hy
    simp only [Finset.mem_union, Finset.mem_singleton, mem_shiftedCell, Prod.ext_iff, Fin.ext_iff,
      r,s] at hx hy
    omega

theorem quiet_of_fast {n : ℕ} (m : ℕ)
    (h : ∀ c : Cell n, fastXor (fun x => (m.testBit (cellId x)).toNat) c = 0) :
    Quiet (maskBoard (n := n) m) := by
  funext c
  rw [mulVec_apply_neighbors]
  have hh := congrArg (fun b => bitAt b 0) (h c)
  rw [← xor_neighbors_fast, bitAt_fold] at hh
  change ∑ x ∈ neighbors c, bitAt m (cellId x) = 0
  convert! hh using 1
  · apply Finset.sum_congr rfl
    intro x _
    simp only [bitAt]
    cases m.testBit (cellId x) <;> decide

end LightsOutBridge
