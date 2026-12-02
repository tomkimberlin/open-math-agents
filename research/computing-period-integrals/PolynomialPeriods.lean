import MomentValues
open MeasureTheory Real
open scoped BigOperators

namespace IntegralMethods.Beukers

/-- Rational and zeta(2) coefficients, in that order. -/
def coefficients (r s : ℕ) : ℚ × ℚ :=
  if r = s then (-squaresBefore r, 1)
  else if r < s then (harmonicBlock r (s-r), 0)
  else (harmonicBlock s (r-s), 0)

theorem evaluate_monomial (r s : ℕ) :
    moment r s = ((coefficients r s).1 : ℝ) + ((coefficients r s).2 : ℝ) * (π^2/6) := by
  rcases lt_trichotomy r s with hrs | rfl | hrs
  · have h := offDiagonal r (s-r) (by omega)
    rw [show r + (s-r) = s by omega] at h
    simpa [coefficients, hrs.ne, hrs] using h
  · simpa [coefficients, sub_eq_neg_add] using diagonal r
  · have h := offDiagonal s (r-s) (by omega)
    rw [show s + (r-s) = r by omega, moment_comm] at h
    simpa [coefficients, hrs.ne', hrs.not_gt] using h

/-- A finitely supported monomial expansion of a rational bivariate polynomial. -/
abbrev Numerator := ℕ × ℕ →₀ ℚ

noncomputable def evalPoly (p : Numerator) (z : ℝ × ℝ) : ℝ :=
  ∑ e ∈ p.support, (p e : ℝ) * (z.1 ^ e.1 * z.2 ^ e.2)

def rationalPart (p : Numerator) : ℚ :=
  ∑ e ∈ p.support, p e * (coefficients e.1 e.2).1

def zetaPart (p : Numerator) : ℚ :=
  ∑ e ∈ p.support, p e * (coefficients e.1 e.2).2

/-- Evaluate a whole polynomial input with finite rational arithmetic. -/
theorem evaluate_polynomial (p : Numerator) :
    (∫ z, evalPoly p z / (1 - z.1 * z.2) ∂square) =
      (rationalPart p : ℝ) + (zetaPart p : ℝ) * (π^2/6) := by
  have h z : evalPoly p z / (1 - z.1*z.2) =
      ∑ e ∈ p.support, (p e : ℝ) * kernel e.1 e.2 z := by
    simp only [evalPoly, Finset.sum_div, kernel, mul_div_assoc]
  simp_rw [h]
  rw [integral_finsetSum p.support (fun e _ => (integrable_kernel e.1 e.2).const_mul (p e : ℝ))]
  have hM (r s : ℕ) : (∫ z, kernel r s z ∂square) = moment r s := rfl
  simp only [integral_const_mul, hM, evaluate_monomial,
    rationalPart, zetaPart, Rat.cast_sum, Rat.cast_mul, Finset.sum_mul,
    mul_add, Finset.sum_add_distrib, mul_assoc]

/-- Only the sum of the coefficients of equal powers contributes to the zeta value. -/
theorem zetaPart_eq_diagonal (p : Numerator) :
    zetaPart p = ∑ e ∈ p.support.filter (fun e => e.1 = e.2), p e := by
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro e _
  by_cases he : e.1 = e.2 <;> simp [coefficients, he]
  split <;> simp

end IntegralMethods.Beukers

#print axioms IntegralMethods.Beukers.evaluate_monomial
#print axioms IntegralMethods.Beukers.evaluate_polynomial
#print axioms IntegralMethods.Beukers.zetaPart_eq_diagonal
