import PackedKernel
import PackedWeight

/-! A packed binary recursion checks every translate of one explicit press
pattern by the known quiet generators. It gives a lower bound for the radius
when completeness of those generators is certified. -/

namespace LightsOutBridge

open OMA.S_oeis_a353071

/-- Branch on skipping or using each row mask. -/
def allHeavy (w k : ℕ) : {d : ℕ} → (Fin d → ℕ) → ℕ → Bool
  | 0, _, b => decide (k ≤ packedWeight w b)
  | d+1, masks, b =>
    allHeavy w k (d := d) (fun i => masks i.succ) b &&
    allHeavy w k (d := d) (fun i => masks i.succ) (b ^^^ masks 0)

theorem maskBoard_xor {n : ℕ} (x y : ℕ) :
    maskBoard (n := n) (x ^^^ y) = maskBoard x + maskBoard y := by
  funext c
  exact bitAt_xor _ _ _

theorem allHeavy_sound {n d k : ℕ} (masks : Fin d → ℕ) (b : ℕ)
    (h : allHeavy (n*n) k masks b = true) (x : Fin d → ZMod 2) :
    k ≤ weight ((maskBoard b : Board n) + combine (generator masks) x) := by
  induction d generalizing b with
  | zero =>
    have hweight : k ≤ packedWeight (n*n) b := of_decide_eq_true h
    have hw : weight (maskBoard b : Board n) = packedWeight (n*n) b := weight_of_mask b
    simpa [combine, hw] using hweight
  | succ d ih =>
    have hall := Bool.and_eq_true_iff.mp h
    rw [combine, Fin.sum_univ_succ]
    rcases binary_cases (x 0) with hx | hx
    · rw [hx, zero_smul, zero_add]
      exact ih (fun i => masks i.succ) b hall.1 (fun i => x i.succ)
    · rw [hx, one_smul, ← add_assoc]
      have htail := ih (fun i => masks i.succ) (b ^^^ masks 0) hall.2 (fun i => x i.succ)
      rw [maskBoard_xor] at htail
      exact htail

theorem lower_of_packed_witness {n d k : ℕ} (masks : Fin d → ℕ) (b : ℕ)
    (complete : ∀ q : Board n, Quiet q → ∃ x, q = combine (generator masks) x)
    (h : allHeavy (n*n) k masks b = true) : k ≤ worstCost n := by
  apply le_worstCost_of_quiet
  refine ⟨maskBoard b, ?_⟩
  intro q hq
  obtain ⟨x, rfl⟩ := complete q hq
  exact allHeavy_sound masks b h x

end LightsOutBridge
