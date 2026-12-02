import UnitLine

namespace OMA.ToricTrinomials

/-- The two torsion points on x + y = 1 are obtained from a pair of
conjugate primitive cube roots by changing both signs. -/
theorem torsionLine_one_encard : (TorsionLine 1 1 1).encard = 2 := by
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ℂ 3
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (by decide)
  have hsum := hζ.geom_sum_eq_zero (by decide)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one] at hsum
  let x : ℂˣ := Units.mk0 (-ζ) (neg_ne_zero.mpr hζ0)
  let y : ℂˣ := Units.mk0 (-ζ ^ 2) (neg_ne_zero.mpr (pow_ne_zero _ hζ0))
  have hx : IsOfFinOrder (x : ℂ) := by
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨6, by decide, ?_⟩
    change (-ζ) ^ 6 = 1
    calc
      (-ζ) ^ 6 = (ζ ^ 3) ^ 2 := by ring
      _ = 1 := by rw [hζ.pow_eq_one, one_pow]
  have hy : IsOfFinOrder (y : ℂ) := by
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨6, by decide, ?_⟩
    change (-ζ ^ 2) ^ 6 = 1
    calc
      (-ζ ^ 2) ^ 6 = (ζ ^ 3) ^ 4 := by ring
      _ = 1 := by rw [hζ.pow_eq_one, one_pow]
  have hxy : (x : ℂ) + (y : ℂ) = 1 := by
    change (-ζ) + (-ζ^2) = 1
    linear_combination -hsum
  have hne : x ≠ y := by
    intro he
    have h := congrArg (fun u : ℂˣ => (u : ℂ)) he
    change -ζ = -ζ^2 at h
    have hfactor : ζ * (ζ - 1) = 0 := by linear_combination h
    exact hζ.ne_one (by decide) (sub_eq_zero.mp ((mul_eq_zero.mp hfactor).resolve_left hζ0))
  have sub : ({(x,y),(y,x)} : Set Torus) ⊆ TorsionLine 1 1 1 := by
    intro z hz
    rcases hz with h | h
    · subst z
      exact ⟨hx,hy, by simpa using hxy⟩
    · have he : z = (y,x) := h
      subst z
      exact ⟨hy,hx, by simpa [add_comm] using hxy⟩
  apply le_antisymm (torsionLine_encard_le_two _ _ _ one_ne_zero one_ne_zero one_ne_zero)
  have distinct : (x,y) ≠ (y,x) := fun h => hne (congrArg Prod.fst h)
  simpa only [Set.encard_pair distinct] using Set.encard_le_encard sub

end OMA.ToricTrinomials
#print axioms OMA.ToricTrinomials.torsionLine_one_encard
