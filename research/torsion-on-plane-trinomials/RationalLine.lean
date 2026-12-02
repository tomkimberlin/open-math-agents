import Trinomials

/-! # A finite test for trinomial torsion points over the rationals

The trace of either line coordinate is rational by the cosine law. It is also an
algebraic integer because both the coordinate and its inverse have finite order.
Consequently it belongs to {-2,-1,0,1,2}; these traces give twelfth roots of unity.
-/

open scoped ComplexConjugate
namespace OMA.ToricTrinomials

theorem integral_of_torsion (z : ℂ) (hz : IsOfFinOrder z) : IsIntegral ℤ z := by
  obtain ⟨m,hm,he⟩ := isOfFinOrder_iff_pow_eq_one.mp hz
  exact IsIntegral.of_pow hm (he ▸ isIntegral_one)

/-- A unit root with rational trace z + z⁻¹ has order dividing twelve. -/
theorem pow_twelve_of_rational_trace (z : ℂˣ) (hz : IsOfFinOrder (z : ℂ))
    (hr : ∃ q : ℚ, (z : ℂ) + (z : ℂ)⁻¹ = q) : (z : ℂ)^12 = 1 := by
  have hu : IsOfFinOrder z := Units.isOfFinOrder_val.mp hz
  have hinv : IsOfFinOrder ((z : ℂ)⁻¹) := by
    simpa only [Units.val_inv_eq_inv_val] using Units.isOfFinOrder_val.mpr hu.inv
  have hi := (integral_of_torsion _ hz).add (integral_of_torsion _ hinv)
  obtain ⟨k,hk⟩ := hi.exists_int_iff_exists_rat.mp hr
  have hb : |(k : ℝ)| ≤ 2 := by
    calc
      _ = ‖(k : ℂ)‖ := (Complex.norm_intCast k).symm
      _ = ‖(z : ℂ) + (z : ℂ)⁻¹‖ := by rw [hk]
      _ ≤ ‖(z : ℂ)‖ + ‖(z : ℂ)⁻¹‖ := norm_add_le _ _
      _ = 2 := by simp [hz.norm_eq_one]; norm_num
  have klo : -2 ≤ k := by exact_mod_cast (abs_le.mp hb).1
  have khi : k ≤ 2 := by exact_mod_cast (abs_le.mp hb).2
  have hp : (z : ℂ)^2 - k * (z : ℂ) + 1 = 0 := by
    field_simp [z.ne_zero] at hk
    linear_combination hk
  interval_cases k
  · have h : ((z : ℂ)+1)^2 = 0 := by push_cast at hp; linear_combination hp
    have he : (z : ℂ) = -1 := by linear_combination (sq_eq_zero_iff.mp h)
    rw [he]; norm_num
  · have h : (z : ℂ)^3 = 1 := by push_cast at hp; linear_combination ((z : ℂ)-1)*hp
    rw [show 12 = 3 * 4 by decide, pow_mul, h, one_pow]
  · have h : (z : ℂ)^2 = -1 := by push_cast at hp; linear_combination hp
    rw [show 12 = 2 * 6 by decide, pow_mul, h]; norm_num
  · have h : (z : ℂ)^3 = -1 := by push_cast at hp; linear_combination ((z : ℂ)+1)*hp
    rw [show 12 = 3 * 4 by decide, pow_mul, h]; norm_num
  · have h : ((z : ℂ)-1)^2 = 0 := by push_cast at hp; linear_combination hp
    have he := sub_eq_zero.mp (sq_eq_zero_iff.mp h)
    rw [he, one_pow]

theorem rational_trace (A B C : ℚ) (hA : A ≠ 0) (hC : C ≠ 0) (p : Torus)
    (hp : p ∈ TorsionLine A B C) :
    ∃ q : ℚ, (p.1 : ℂ) + (p.1 : ℂ)⁻¹ = q := by
  obtain ⟨hx,hy,hl⟩ := hp
  let x : ℂ := p.1
  let y : ℂ := p.2
  change (A:ℂ)*x + (B:ℂ)*y = C at hl
  have hcj := congrArg (starRingEnd ℂ) hl
  simp only [map_add, map_mul, map_ratCast] at hcj
  rw [← Complex.inv_eq_conj hx.norm_eq_one, ← Complex.inv_eq_conj hy.norm_eq_one] at hcj
  have he : ((C:ℂ)-A*x)*((C:ℂ)-A*x⁻¹) = (B:ℂ)^2 := by
    rw [show (C:ℂ)-A*x = (B:ℂ)*y by linear_combination -hl,
        show (C:ℂ)-A*x⁻¹ = (B:ℂ)*y⁻¹ by linear_combination -hcj]
    field_simp [show y ≠ 0 from p.2.ne_zero]
  refine ⟨(C^2+A^2-B^2)/(A*C), ?_⟩
  change x + x⁻¹ = _
  push_cast
  have hA' : (A:ℂ) ≠ 0 := by exact_mod_cast hA
  have hC' : (C:ℂ) ≠ 0 := by exact_mod_cast hC
  apply (eq_div_iff (mul_ne_zero hA' hC')).mpr
  have hxx : x*x⁻¹ = 1 := mul_inv_cancel₀ p.1.ne_zero
  linear_combination -he + (A:ℂ)^2 * (hxx)

/-- Checking the 144 pairs of twelfth roots includes every torsion point on
a genuine rational line in the two-torus. -/
theorem rational_line_torsion_test (A B C : ℚ) (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0)
    (p : Torus) : p ∈ TorsionLine A B C ↔
      (p.1 : ℂ)^12 = 1 ∧ (p.2 : ℂ)^12 = 1 ∧
      (A:ℂ)*(p.1:ℂ) + (B:ℂ)*(p.2:ℂ) = C := by
  constructor
  · intro h
    have swap : (p.2,p.1) ∈ TorsionLine B A C := ⟨h.2.1, h.1, by simpa [add_comm] using h.2.2⟩
    exact ⟨pow_twelve_of_rational_trace _ h.1 (rational_trace A B C hA hC p h),
      pow_twelve_of_rational_trace _ h.2.1 (rational_trace B A C hB hC _ swap), h.2.2⟩
  · rintro ⟨hx,hy,h⟩
    exact ⟨isOfFinOrder_iff_pow_eq_one.mpr ⟨12, by decide, hx⟩,
      isOfFinOrder_iff_pow_eq_one.mpr ⟨12, by decide, hy⟩, h⟩

end OMA.ToricTrinomials
#print axioms OMA.ToricTrinomials.rational_line_torsion_test
