import Mathlib

/-! A one-variable affine calculation for the comparison requested by Jeffrey
Giansiracusa (MathOverflow 72613). Grigory Mikhalkin's draft *Tropical Geometry*,
chapter 2, immediately before Definition 2.8, gives the formal versus functional
example with an arbitrary middle coefficient at most the ordinary real zero.
We take that coefficient to be zero, the multiplicative unit, and also track
this pair through ordinary semiring localization at the polynomial 1 + X. -/

open Polynomial Tropical

namespace MO72613.Functional

/-- Mathlib takes a minimum in the specified order. Reversing the order on the
finite real coordinates makes this tropical addition the ordinary maximum.
The adjoined top of the reversed order represents negative infinity. -/
abbrev T := Tropical (WithTop ℝᵒᵈ)

/-- The point with finite real coordinate x in the max-plus convention. -/
noncomputable def finitePoint (x : ℝ) : T := trop ((OrderDual.toDual x : ℝᵒᵈ) : WithTop ℝᵒᵈ)

theorem finitePoint_max (x y : ℝ) : finitePoint (max x y) = finitePoint x + finitePoint y := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, Tropical.add_eq_right]
    exact WithTop.coe_le_coe.mpr h
  · rw [max_eq_left h, Tropical.add_eq_left]
    exact WithTop.coe_le_coe.mpr h

theorem finitePoint_add (x y : ℝ) : finitePoint (x + y) = finitePoint x * finitePoint y := rfl

abbrev P := Polynomial T
noncomputable def sparse : P := 1 + X^2
noncomputable def filled : P := 1 + X + X^2
noncomputable def denominator : P := 1 + X

theorem distinct_formal : sparse ≠ filled := by
  intro h
  have h1 := congrArg (fun p : P => p.coeff 1) h
  simp [sparse, filled, Polynomial.coeff_X_pow, Polynomial.coeff_one] at h1

/-- Both evaluations are the larger of zero and twice the input in ordinary
real coordinates, with equality also at the tropical zero (negative infinity). -/
theorem identical_values (z : T) : sparse.eval z = filled.eval z := by
  simp only [sparse, filled, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_one,
    Polynomial.eval_X]
  rcases le_total 1 z with h | h
  · rw [Tropical.add_eq_left h]
  · have h2 : z^2 ≤ z := by simpa [pow_two] using mul_le_mul_right h z
    rw [Tropical.add_eq_right h, Tropical.add_eq_right h2, Tropical.add_eq_right (h2.trans h)]

private theorem double_polynomial (p : P) : p+p=p := by
  ext i
  exact Tropical.add_self _

/-- The same finite denominator equalizes these *formal* polynomial products. -/
theorem equal_after_multiplication : denominator * sparse = denominator * filled := by
  calc
    denominator * sparse = (1 + X^3) + (X + X^2 : P) := by unfold denominator sparse; ring
    _ = (1 + X^3) + ((X+X^2) + (X+X^2) : P) := by rw [double_polynomial]
    _ = denominator * filled := by unfold denominator filled; ring

/-- The universal localization statement applies to any multiplicative system
containing the denominator. -/
theorem same_in_localization (M : Submonoid P) (S : Type*) [CommSemiring S] [Algebra P S]
    [IsLocalization M S] (hm : denominator ∈ M) :
    algebraMap P S sparse = algebraMap P S filled :=
  (IsLocalization.eq_iff_exists M S).mpr ⟨⟨denominator,hm⟩,equal_after_multiplication⟩

theorem same_away :
    algebraMap P (Localization.Away denominator) sparse =
      algebraMap P (Localization.Away denominator) filled :=
  same_in_localization _ _ (Submonoid.mem_powers denominator)

/-- The denominator takes finite values at all points, even at negative infinity. -/
theorem denominator_nowhere_zero (z : T) : denominator.eval z ≠ 0 := by
  simp [denominator, Tropical.add_eq_zero_iff]

theorem eval_monotone (q : P) : Monotone (fun z : T => q.eval z) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    intro x y hxy
    simp only [Polynomial.eval_add]
    exact add_le_add (hp hxy) (hq hxy)
  | monomial n a =>
    intro x y hxy
    simp only [Polynomial.eval_monomial]
    exact mul_le_mul_right (pow_le_pow_left' hxy n) a

/-- Inverting the denominator goes beyond polynomial functions: no polynomial
can represent its reciprocal on the entire tropical affine line. -/
theorem denominator_no_polynomial_inverse :
    ¬ ∃ q : P, ∀ z : T, denominator.eval z * q.eval z = 1 := by
  rintro ⟨q,hq⟩
  have h1 : q.eval 1 = 1 := by simpa [denominator, Tropical.add_self] using hq 1
  have hz : finitePoint 1 < (1 : T) := by
    apply WithTop.coe_lt_coe.mpr
    change (0 : ℝ) < 1
    norm_num
  have hmono : q.eval (finitePoint 1) ≤ 1 := h1 ▸ eval_monotone q hz.le
  have hprod := mul_le_mul_right hmono (finitePoint 1)
  rw [mul_one] at hprod
  have hval : finitePoint 1 * q.eval (finitePoint 1) = 1 := by
    simpa [denominator, Tropical.add_eq_right hz.le] using hq (finitePoint 1)
  exact hz.not_ge (hval ▸ hprod)

theorem denominator_nonunit : ¬ IsUnit denominator := by
  rintro ⟨u, hu⟩
  apply denominator_no_polynomial_inverse
  refine ⟨↑u⁻¹, fun z => ?_⟩
  rw [← hu, ← Polynomial.eval_mul, Units.mul_inv, Polynomial.eval_one]

/-- The closed set of ordinary ideal primes containing 1 + X has a maximal
point, although it contains no zero-kernel of point evaluation. -/
theorem exists_maximal_off_evaluations :
    ∃ m : Ideal P, m.IsMaximal ∧ m.IsPrime ∧ denominator ∈ m ∧
      ∀ z : T, m ≠ RingHom.ker (Polynomial.evalRingHom z) := by
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal (Ideal.span ({denominator} : Set P))
    (mt Ideal.span_singleton_eq_top.mp denominator_nonunit)
  have hmem : denominator ∈ m := hle (Ideal.subset_span (Set.mem_singleton _))
  refine ⟨m, hm, hm.isPrime, hmem, ?_⟩
  intro z heq
  rw [heq] at hmem
  exact denominator_nowhere_zero z hmem

end MO72613.Functional

#print axioms MO72613.Functional.distinct_formal
#print axioms MO72613.Functional.identical_values
#print axioms MO72613.Functional.equal_after_multiplication
#print axioms MO72613.Functional.same_away

#print axioms MO72613.Functional.denominator_no_polynomial_inverse
#print axioms MO72613.Functional.exists_maximal_off_evaluations
