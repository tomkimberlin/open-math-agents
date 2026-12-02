import Mathlib

/-! # Unit-modulus points of affine lines in the complex two-torus

Normalizing the line equation gives a point with specified distances from zero
and one. There are at most two such points, interchanged by complex conjugation.
Finite multiplicative order forces modulus one.
-/

open scoped ComplexConjugate
namespace OMA.ToricTrinomials

abbrev Torus := ℂˣ × ℂˣ

def UnitLine (a b c : ℂ) : Set Torus :=
  {z | ‖(z.1 : ℂ)‖ = 1 ∧ ‖(z.2 : ℂ)‖ = 1 ∧ a * (z.1 : ℂ) + b * (z.2 : ℂ) = c}

def TorsionLine (a b c : ℂ) : Set Torus :=
  {z | IsOfFinOrder (z.1 : ℂ) ∧ IsOfFinOrder (z.2 : ℂ) ∧
    a * (z.1 : ℂ) + b * (z.2 : ℂ) = c}

/-- Reflection in the real axis accounts for the two intersections of the circles. -/
theorem two_circle_intersections {z w : ℂ} (h₀ : ‖z‖ = ‖w‖) (h₁ : ‖1-z‖ = ‖1-w‖) :
    z = w ∨ z = conj w := by
  have hs (u v : ℂ) (h : ‖u‖ = ‖v‖) :
      u.re * u.re + u.im * u.im = v.re * v.re + v.im * v.im := by
    change Complex.normSq u = Complex.normSq v
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, h]
  have h := hs z w h₀
  have k := hs (1-z) (1-w) h₁
  simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub] at k
  have hre : z.re = w.re := by nlinarith
  rw [hre] at h
  have him : (z.im - w.im) * (z.im + w.im) = 0 := by nlinarith
  rcases mul_eq_zero.mp him with hsame | hopp
  · exact Or.inl (Complex.ext hre (by linarith))
  · exact Or.inr (Complex.ext (by simpa using hre) (by rw [Complex.conj_im]; linarith))

/-- The bound in extended naturals asserts finiteness along with the cardinal estimate. -/
theorem unitLine_encard_le_two (a b c : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    (UnitLine a b c).encard ≤ 2 := by
  classical
  rcases (UnitLine a b c).eq_empty_or_nonempty with he | ⟨w,hw⟩
  · simp [he]
  let f (z : Torus) : ℂ := a * (z.1 : ℂ) / c
  have sizes (z : Torus) (hz : z ∈ UnitLine a b c) :
      ‖f z‖ = ‖a‖ / ‖c‖ ∧ ‖1 - f z‖ = ‖b‖ / ‖c‖ := by
    obtain ⟨hx,hy,hl⟩ := hz
    have hrearrange : 1 - f z = b * (z.2 : ℂ) / c := by
      dsimp [f]
      field_simp
      linear_combination -hl
    simp [f, hx, hrearrange, hy]
  have maps : Set.MapsTo f (UnitLine a b c) {f w, conj (f w)} := by
    intro z hz
    exact two_circle_intersections ((sizes z hz).1.trans (sizes w hw).1.symm)
      ((sizes z hz).2.trans (sizes w hw).2.symm)
  have inj : Set.InjOn f (UnitLine a b c) := by
    intro z hz w hw hf
    have hx : (z.1 : ℂ) = (w.1 : ℂ) :=
      mul_left_cancel₀ ha ((div_left_inj' hc).mp hf)
    have hy : (z.2 : ℂ) = (w.2 : ℂ) := by
      apply mul_left_cancel₀ hb
      have hzline := hz.2.2
      rw [hx] at hzline
      exact add_left_cancel (hzline.trans hw.2.2.symm)
    exact Prod.ext (Units.ext hx) (Units.ext hy)
  calc
    _ ≤ _ := Set.encard_le_encard_of_injOn maps inj
    _ ≤ 2 := by
      have h := Set.encard_insert_le ({conj (f w)} : Set ℂ) (f w)
      rwa [Set.encard_singleton, show (1 : ℕ∞) + 1 = 2 by rfl] at h

theorem torsionLine_encard_le_two (a b c : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    (TorsionLine a b c).encard ≤ 2 := by
  apply le_trans (Set.encard_le_encard ?_) (unitLine_encard_le_two a b c ha hb hc)
  intro z hz
  exact ⟨hz.1.norm_eq_one, hz.2.1.norm_eq_one, hz.2.2⟩

end OMA.ToricTrinomials

#print axioms OMA.ToricTrinomials.unitLine_encard_le_two
#print axioms OMA.ToricTrinomials.torsionLine_encard_le_two
