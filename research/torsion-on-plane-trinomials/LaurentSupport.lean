import Trinomials
import RankOne

namespace OMA.ToricTrinomials

open OMA.RankOneTrinomials (character trinomial torsion)

/-- Twice the signed area of the triangle of the three Laurent exponents. -/
def exponentDet (x y z : ℤ × ℤ) : ℤ :=
  (y.1 - x.1) * (z.2 - x.2) - (y.2 - x.2) * (z.1 - x.1)

def LaurentTorsion (A B C : ℂ) (x y z : ℤ × ℤ) : Set Torus :=
  {w | torsion w ∧ trinomial A B C x y z w = 0}

private theorem char_difference (x y : ℤ × ℤ) (w : Torus) :
    character x.1 x.2 w * character (y.1-x.1) (y.2-x.2) w = character y.1 y.2 w := by
  dsimp only [character]
  calc
    _ = (w.1^x.1 * w.1^(y.1-x.1)) * (w.2^x.2 * w.2^(y.2-x.2)) := by ac_rfl
    _ = _ := by rw [← zpow_add, ← zpow_add, add_sub_cancel, add_sub_cancel]

/-- Division by the first character preserves exactly the original vanishing set on the torus. -/
theorem normalize_laurent (A B C : ℂ) (x y z : ℤ × ℤ) :
    LaurentTorsion A B C x y z =
      TorsionTrinomial B C (-A) (y.1-x.1) (y.2-x.2) (z.1-x.1) (z.2-x.2) := by
  ext w
  have hfac : trinomial A B C x y z w = (character x.1 x.2 w : ℂ) *
      (A + B * (character (y.1-x.1) (y.2-x.2) w : ℂ) + C * (character (z.1-x.1) (z.2-x.2) w : ℂ)) := by
    dsimp only [trinomial]
    rw [← char_difference x y w, ← char_difference x z w]
    push_cast
    ring
  have hzero := (character x.1 x.2 w).ne_zero
  have hn : ∀ m n : ℤ, (character m n w : ℂ) = (w.1 : ℂ)^m * (w.2 : ℂ)^n := by
    intro m n
    simp [character, Units.val_zpow_eq_zpow_val]
  change ((_ ∧ _) ∧ _ = _) ↔ _ ∧ _ ∧ _
  rw [hfac, mul_eq_zero, or_iff_right hzero, hn, hn]
  constructor
  · rintro ⟨⟨hx,hy⟩,he⟩
    exact ⟨hx,hy,by linear_combination he⟩
  · rintro ⟨hx,hy,he⟩
    exact ⟨⟨hx,hy⟩,by linear_combination he⟩

/-- For a nondegenerate triangle of exponents the torsion count is 0, |det| or 2|det|.
This is an equality of extended cardinalities, so it certifies finiteness too. -/
theorem laurent_counts (A B C : ℂ) (ha : A ≠ 0) (hb : B ≠ 0) (hc : C ≠ 0)
    (x y z : ℤ × ℤ) (hd : exponentDet x y z ≠ 0) :
    ∃ k : ℕ, k ≤ 2 ∧ (LaurentTorsion A B C x y z).encard = (k * (exponentDet x y z).natAbs : ℕ) := by
  rw [normalize_laurent, torsionTrinomial_encard B C (-A) hb hc (neg_ne_zero.mpr ha) _ _ _ _ hd]
  have h := torsionLine_encard_le_two B C (-A) hb hc (neg_ne_zero.mpr ha)
  have hf := Set.finite_of_encard_le_coe (k := 2) h
  refine ⟨(TorsionLine B C (-A)).ncard, ?_, ?_⟩
  · exact_mod_cast (show ((TorsionLine B C (-A)).ncard : ℕ∞) ≤ (2 : ℕ) by rw [hf.cast_ncard_eq]; exact h)
  · rw [Nat.cast_mul, hf.cast_ncard_eq]; rfl

theorem raw_sharp (x y z : ℤ × ℤ) (hd : exponentDet x y z ≠ 0) :
    (LaurentTorsion (-1) 1 1 x y z).encard = 2 * (exponentDet x y z).natAbs := by
  rw [normalize_laurent, neg_neg, torsionTrinomial_sharp _ _ _ _ hd]
  rfl

end OMA.ToricTrinomials
#print axioms OMA.ToricTrinomials.laurent_counts
#print axioms OMA.ToricTrinomials.raw_sharp
