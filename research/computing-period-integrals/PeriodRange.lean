import PolynomialPeriods
import IrrationalZetaTwo
open MeasureTheory Real
open scoped BigOperators

namespace IntegralMethods.Beukers

noncomputable def period (p : Numerator) : ℝ :=
  ∫ z, evalPoly p z / (1 - z.1 * z.2) ∂square

theorem irrational_iff_diagonal (p : Numerator) :
    Irrational (period p) ↔ (∑ e ∈ p.support.filter (fun e => e.1 = e.2), p e) ≠ 0 := by
  rw [period, evaluate_polynomial, irrational_ratCast_add_iff, irrational_ratCast_mul_iff,
    zetaPart_eq_diagonal, and_iff_left irrational_zeta_two]

private theorem coefficientPair (a b : ℚ) :
    ∃ p : Numerator, rationalPart p = a ∧ zetaPart p = b := by
  let p : Numerator := Finsupp.single (1,0) a + Finsupp.single (0,0) b
  refine ⟨p, ?_, ?_⟩
  · change p.sum (fun e c => c * (coefficients e.1 e.2).1) = a
    simp [p, Finsupp.sum_add_index', Finsupp.sum_single_index, add_mul,
      coefficients, squaresBefore, harmonicBlock]
  · change p.sum (fun e c => c * (coefficients e.1 e.2).2) = b
    simp [p, Finsupp.sum_add_index', Finsupp.sum_single_index, add_mul,
      coefficients]

/-- Every number in the indicated rational span is attained, already by a+bX. -/
theorem range_period :
    Set.range period = {x | ∃ a b : ℚ, x = (a : ℝ) + (b : ℝ) * (π^2/6)} := by
  ext x
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨_, _, evaluate_polynomial p⟩
  · rintro ⟨a, b, rfl⟩
    obtain ⟨p, ha, hb⟩ := coefficientPair a b
    exact ⟨p, by rw [period, evaluate_polynomial, ha, hb]⟩

end IntegralMethods.Beukers

#print axioms IntegralMethods.Beukers.irrational_iff_diagonal
#print axioms IntegralMethods.Beukers.range_period
