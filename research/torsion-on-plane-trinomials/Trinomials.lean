import MonomialFibers
import SharpLine

namespace OMA.ToricTrinomials

open OMA.TorusMonomials (monomialMap finite_fiber_card torsion_of_image)

/-- Preimages of finite sets under a full-rank torus monomial map have constant multiplicity. -/
theorem finite_targets_encard (a b c d : ℤ) (hdet : a*d-b*c ≠ 0) (s : Set Torus)
    (hs : s.Finite) :
    ((monomialMap a b c d) ⁻¹' s).encard = s.encard * (a*d-b*c).natAbs := by
  let f := monomialMap a b c d
  change (f ⁻¹' s).encard = _
  induction s, hs using Set.Finite.induction_on with
  | empty => simp
  | @insert t s hts hs ih =>
    let fiber := {p : Torus | f p = t}
    obtain ⟨hfin,hcard⟩ := finite_fiber_card a b c d hdet t
    have hf : fiber.encard = (a*d-b*c).natAbs := by
      rw [← Set.Finite.cast_ncard_eq hfin, hcard]
    have disj : Disjoint (f ⁻¹' s) fiber := by
      refine Set.disjoint_left.mpr ?_
      intro p hp hpf
      exact hts ((show f p = t from hpf) ▸ (show f p ∈ s from hp))
    have pullback : f ⁻¹' insert t s = (f ⁻¹' s) ∪ fiber := by
      ext p
      simp [fiber, or_comm]
    rw [pullback, Set.encard_union_eq disj, ih, hf, Set.encard_insert_of_notMem hts, add_mul, one_mul]

/-- After division by a nonzero monomial, every three-term equation has this form. -/
def TorsionTrinomial (A B C : ℂ) (a b c d : ℤ) : Set Torus :=
  {p | IsOfFinOrder (p.1 : ℂ) ∧ IsOfFinOrder (p.2 : ℂ) ∧
    A * ((p.1 : ℂ) ^ a * (p.2 : ℂ) ^ b) + B * ((p.1 : ℂ) ^ c * (p.2 : ℂ) ^ d) = C}

theorem torsionTrinomial_eq_preimage (A B C : ℂ) (a b c d : ℤ) (hd : a*d-b*c ≠ 0) :
    TorsionTrinomial A B C a b c d = (monomialMap a b c d) ⁻¹' TorsionLine A B C := by
  ext p
  change (_ ∧ _ ∧ _) ↔ _ ∧ _ ∧ _
  have eqn : (A * ((monomialMap a b c d p).1 : ℂ) + B * ((monomialMap a b c d p).2 : ℂ) = C) ↔
      A * ((p.1 : ℂ)^a * (p.2 : ℂ)^b) + B * ((p.1 : ℂ)^c * (p.2 : ℂ)^d) = C := by
    simp [monomialMap, Units.val_zpow_eq_zpow_val]
  constructor
  · rintro ⟨hx,hy,h⟩
    have hx' := Units.isOfFinOrder_val.mp hx
    have hy' := Units.isOfFinOrder_val.mp hy
    exact ⟨Units.isOfFinOrder_val.mpr (hx'.zpow.mul hy'.zpow),
      Units.isOfFinOrder_val.mpr (hx'.zpow.mul hy'.zpow), eqn.mpr h⟩
  · rintro ⟨hx,hy,h⟩
    obtain ⟨h₁,h₂⟩ := torsion_of_image a b c d hd p hx hy
    exact ⟨h₁,h₂,eqn.mp h⟩

theorem torsionTrinomial_encard (A B C : ℂ) (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0)
    (a b c d : ℤ) (hd : a*d-b*c ≠ 0) :
    (TorsionTrinomial A B C a b c d).encard = (TorsionLine A B C).encard * (a*d-b*c).natAbs := by
  rw [torsionTrinomial_eq_preimage A B C a b c d hd]
  exact finite_targets_encard a b c d hd _ (Set.finite_of_encard_le_coe
    (k := 2) (torsionLine_encard_le_two A B C hA hB hC))

theorem torsionTrinomial_bound (A B C : ℂ) (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0)
    (a b c d : ℤ) (hd : a*d-b*c ≠ 0) :
    (TorsionTrinomial A B C a b c d).encard ≤ 2 * (a*d-b*c).natAbs := by
  rw [torsionTrinomial_encard A B C hA hB hC a b c d hd]
  gcongr
  exact torsionLine_encard_le_two A B C hA hB hC

theorem torsionTrinomial_sharp (a b c d : ℤ) (hd : a*d-b*c ≠ 0) :
    (TorsionTrinomial 1 1 1 a b c d).encard = 2 * (a*d-b*c).natAbs := by
  rw [torsionTrinomial_encard 1 1 1 one_ne_zero one_ne_zero one_ne_zero a b c d hd, torsionLine_one_encard]

end OMA.ToricTrinomials

#print axioms OMA.ToricTrinomials.torsionTrinomial_bound
#print axioms OMA.ToricTrinomials.torsionTrinomial_sharp
