/-
Copyright (c) 2022 Bhavik Mehta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors of the reused integral lemmas: Bhavik Mehta.
Adaptation to the irrationality of π²: @tomkimberlin.
-/
import Mathlib.Analysis.Real.Pi.Irrational

/-! # The irrationality of ζ(2) via Cartwright’s integrals

The private analytic lemmas through `I_le` below are reproduced from Bhavik
Mehta's Mathlib.Analysis.Real.Pi.Irrational at Mathlib commit
0df444a360eaa60ab8c11dca51a86af692955474. They give two integrations by
parts, positivity, and a uniform bound. The new normalization makes explicit
that the recurrence depends on the angle only through its square. For a
published proof by a different integral method, see F. Beukers, “Legendre
polynomials in irrationality proofs,” Bulletin of the Australian Mathematical
Society 22 (1980), Theorem 2 (https://doi.org/10.1017/S0004972700006742).
The upstream Lean source and license are available at
https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Real/Pi/Irrational.lean.
-/

namespace IntegralMethods.Beukers
noncomputable section
open intervalIntegral MeasureTheory.MeasureSpace Set Polynomial Real Filter
open scoped Nat

/-- The sequence of integrals used for Cartwright's proof of irrationality of `π`. -/
private def I (n : ℕ) (θ : ℝ) : ℝ := ∫ x in (-1)..1, (1 - x ^ 2) ^ n * cos (x * θ)

variable {n : ℕ} {θ : ℝ}

private lemma I_zero : I 0 θ * θ = 2 * sin θ := by
  rw [mul_comm, I]
  simp [mul_integral_comp_mul_right, two_mul]

/--
Auxiliary for the proof that `π` is irrational.
While it is most natural to give the recursive formula for `I (n + 2) θ`, as well as give the second
base case of `I 1 θ`, it is in fact more convenient to give the recursive formula for `I (n + 1) θ`
in terms of `I n θ` and `I (n - 1) θ` (note the natural subtraction!).
Despite the usually inconvenient subtraction, this in fact allows deducing both of the above facts
with significantly fewer analysis computations.
In addition, note the `0 ^ n` on the right-hand side - this is intentional, and again allows
combining the proof of the "usual" recursion formula and the base case `I 1 θ`.
-/
private lemma recursion' (n : ℕ) :
    I (n + 1) θ * θ ^ 2 = - (2 * 2 * ((n + 1) * (0 ^ n * cos θ))) +
      2 * (n + 1) * (2 * n + 1) * I n θ - 4 * (n + 1) * n * I (n - 1) θ := by
  rw [I]
  let f (x : ℝ) : ℝ := 1 - x ^ 2
  let u₁ (x : ℝ) : ℝ := f x ^ (n + 1)
  let u₁' (x : ℝ) : ℝ := - (2 * (n + 1) * x * f x ^ n)
  let v₁ (x : ℝ) : ℝ := sin (x * θ)
  let v₁' (x : ℝ) : ℝ := cos (x * θ) * θ
  let u₂ (x : ℝ) : ℝ := x * (f x) ^ n
  let u₂' (x : ℝ) : ℝ := (f x) ^ n - 2 * n * x ^ 2 * (f x) ^ (n - 1)
  let v₂ (x : ℝ) : ℝ := cos (x * θ)
  let v₂' (x : ℝ) : ℝ := -sin (x * θ) * θ
  have hfd : Continuous f := by fun_prop
  have hu₁d : Continuous u₁' := by fun_prop
  have hv₁d : Continuous v₁' := by fun_prop
  have hu₂d : Continuous u₂' := by fun_prop
  have hv₂d : Continuous v₂' := by fun_prop
  have hu₁_eval_one : u₁ 1 = 0 := by simp only [u₁, f]; simp
  have hu₁_eval_neg_one : u₁ (-1) = 0 := by simp only [u₁, f]; simp
  have t : u₂ 1 * v₂ 1 - u₂ (-1) * v₂ (-1) = 2 * (0 ^ n * cos θ) := by simp [u₂, v₂, f, ← two_mul]
  have hf (x) : HasDerivAt f (- 2 * x) x := by
    convert! (hasDerivAt_pow 2 x).const_sub 1 using 1
    simp
  have hu₁ (x) : HasDerivAt u₁ (u₁' x) x := by
    convert! (hf x).pow _ using 1
    simp only [Nat.add_succ_sub_one, u₁', Nat.cast_add_one]
    ring
  have hv₁ (x) : HasDerivAt v₁ (v₁' x) x := (hasDerivAt_mul_const θ).sin
  have hu₂ (x) : HasDerivAt u₂ (u₂' x) x := by
    convert! (hasDerivAt_id' x).fun_mul ((hf x).fun_pow _) using 1
    simp only [u₂']
    ring
  have hv₂ (x) : HasDerivAt v₂ (v₂' x) x := (hasDerivAt_mul_const θ).cos
  convert_to (∫ (x : ℝ) in (-1)..1, u₁ x * v₁' x) * θ = _ using 1
  · simp_rw [u₁, v₁', f, ← intervalIntegral.integral_mul_const, sq θ, mul_assoc]
  rw [integral_mul_deriv_eq_deriv_mul (fun x _ => hu₁ x) (fun x _ => hv₁ x)
    (hu₁d.intervalIntegrable _ _) (hv₁d.intervalIntegrable _ _), hu₁_eval_one, hu₁_eval_neg_one,
    zero_mul, zero_mul, sub_zero, zero_sub, ← integral_neg, ← integral_mul_const]
  convert_to ((-2 : ℝ) * (n + 1)) * ∫ (x : ℝ) in (-1)..1, (u₂ x * v₂' x) = _ using 1
  · rw [← integral_const_mul]
    congr 1 with x
    dsimp [u₁', v₁, u₂, v₂']
    ring
  rw [integral_mul_deriv_eq_deriv_mul (fun x _ => hu₂ x) (fun x _ => hv₂ x)
    (hu₂d.intervalIntegrable _ _) (hv₂d.intervalIntegrable _ _),
    mul_sub, t, neg_mul, neg_mul, neg_mul, sub_neg_eq_add]
  have (x : _) : u₂' x = (2 * n + 1) * f x ^ n - 2 * n * f x ^ (n - 1) := by
    cases n with
    | zero => simp [u₂']
    | succ n => ring!
  simp_rw [this, sub_mul, mul_assoc _ _ (v₂ _)]
  have : Continuous v₂ := by fun_prop
  rw [mul_mul_mul_comm, integral_sub, mul_sub, add_sub_assoc]
  · congr 1
    simp_rw [integral_const_mul]
    ring!
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

/--
Auxiliary for the proof that `π` is irrational.
The recursive formula for `I (n + 2) θ * θ ^ 2` in terms of `I n θ` and `I (n + 1) θ`.
-/
private lemma recursion (n : ℕ) :
    I (n + 2) θ * θ ^ 2 =
      2 * (n + 2) * (2 * n + 3) * I (n + 1) θ - 4 * (n + 2) * (n + 1) * I n θ := by
  rw [recursion' (n + 1)]
  push_cast
  ring

/--
Auxiliary for the proof that `π` is irrational.
The second base case for the induction on `n`, giving an explicit formula for `I 1 θ`.
-/
private lemma I_one : I 1 θ * θ ^ 3 = 4 * sin θ - 4 * θ * cos θ := by
  rw [_root_.pow_succ, ← mul_assoc, recursion' 0, sub_mul, add_mul, mul_assoc _ (I 0 θ), I_zero]
  ring

/--
Auxiliary for the proof that `π` is irrational.
The integrand in the definition of `I` is nonnegative and takes a positive value at least one point,
so the integral is positive.
-/
private lemma I_pos : 0 < I n (π / 2) := by
  refine integral_pos (by simp) (by fun_prop) ?_ ⟨0, by simp⟩
  refine fun x hx => mul_nonneg (pow_nonneg ?_ _) ?_
  · rw [sub_nonneg, sq_le_one_iff_abs_le_one, abs_le]
    exact ⟨hx.1.le, hx.2⟩
  refine cos_nonneg_of_neg_pi_div_two_le_of_le ?_ ?_ <;>
  nlinarith [hx.1, hx.2, pi_pos]

/--
Auxiliary for the proof that `π` is irrational.
The integrand in the definition of `I` is bounded by 1 and the interval has length 2, so the
integral is bounded above by `2`.
-/
private lemma I_le (n : ℕ) : I n (π / 2) ≤ 2 := by
  rw [← norm_of_nonneg I_pos.le]
  refine (norm_integral_le_of_norm_le_const ?_).trans (show (1 : ℝ) * _ ≤ _ by norm_num)
  intro x hx
  simp only [uIoc_of_le, neg_le_self_iff, zero_le_one, mem_Ioc] at hx
  rw [norm_eq_abs, abs_mul, abs_pow]
  refine mul_le_one₀ (pow_le_one₀ (abs_nonneg _) ?_) (abs_nonneg _) (abs_cos_le_one _)
  rw [abs_le]
  constructor <;> nlinarith

private abbrev angle : ℝ := π / 2

private def normalized (n : ℕ) : ℝ :=
  I n angle * angle ^ (2*n+1) / n !

private lemma normalized_zero : normalized 0 = 2 := by
  simp [normalized, I_zero, angle, sin_pi_div_two]

private lemma normalized_one : normalized 1 = 4 := by
  simp [normalized, I_one, angle, sin_pi_div_two, cos_pi_div_two]

private lemma normalized_rec (n : ℕ) :
    normalized (n+2) = 2*(2*(n:ℝ)+3)*normalized (n+1) - 4*angle^2*normalized n := by
  have h : I (n+2) angle * angle^(2*(n+2)+1) =
      2*(n+2)*(2*(n:ℝ)+3)*(I (n+1) angle * angle^(2*(n+1)+1)) -
      4*(n+2)*(n+1)*angle^2*(I n angle * angle^(2*n+1)) := by
    calc I (n+2) angle * angle^(2*(n+2)+1) =
        I (n+2) angle * angle^2 * angle^(2*n+3) := by ring
      _ = _ := by rw [recursion]; ring
  unfold normalized
  rw [h]
  simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]
  field_simp
  ring

private lemma cleared_integral (a : ℤ) (b : ℕ) (hr : angle^2 * b = a) :
    ∀ n : ℕ, ∃ z : ℤ, (b:ℝ)^n * normalized n = z
  | 0 => ⟨2, by simp [normalized_zero]⟩
  | 1 => ⟨(b:ℤ)*4, by simp [normalized_one]⟩
  | n+2 => by
    obtain ⟨z, hz⟩ := cleared_integral a b hr n
    obtain ⟨w, hw⟩ := cleared_integral a b hr (n+1)
    refine ⟨2*(2*(n:ℤ)+3)*(b:ℤ)*w - 4*a*b*z, ?_⟩
    push_cast
    rw [normalized_rec, ← hw, ← hz, ← hr]
    ring

/-- The square of π/2 is irrational. Denominator clearing turns a positive,
vanishing sequence into integers under the contrary assumption. -/
theorem irrational_half_pi_sq : Irrational ((π / 2)^2) := by
  change Irrational (angle^2)
  rintro ⟨q,hq⟩
  have hb : (0:ℝ) < q.den := by exact_mod_cast q.pos
  have ht : 0 < angle := pi_div_two_pos
  have hr : angle^2 * q.den = q.num := by
    apply (eq_div_iff hb.ne').mp
    rw [← hq]
    exact_mod_cast (Rat.num_div_den q).symm
  let c := (q.den:ℝ)*angle^2
  have hc : 0 ≤ c := mul_nonneg hb.le (sq_nonneg _)
  have small : ∀ᶠ n : ℕ in atTop, c^n / n ! < 1 / (2*angle) :=
    (FloorSemiring.tendsto_pow_div_factorial_atTop c).eventually_lt_const (by positivity)
  obtain ⟨n, hn⟩ := small.exists
  obtain ⟨z, hz⟩ := cleared_integral _ _ hr n
  have hpos : (0:ℝ) < z := by
    rw [← hz]
    exact mul_pos (pow_pos hb _) (div_pos (mul_pos I_pos (pow_pos ht _)) (by positivity))
  have hlt : (z:ℝ) < 1 := calc
    (z:ℝ) = c^n / n ! * (I n angle * angle) := by
      rw [← hz, normalized, pow_succ angle, pow_mul, show c = (q.den:ℝ)*angle^2 from rfl, mul_pow]
      ring
    _ ≤ c^n / n ! * (2 * angle) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (I_le n) ht.le) (by positivity)
    _ < 1 := (lt_div_iff₀ (by positivity : 0 < 2*angle)).mp hn
  norm_cast at hpos hlt
  omega

theorem irrational_pi_sq : Irrational (π^2) := by
  convert irrational_half_pi_sq.mul_natCast (m := 4) (by decide) using 1
  norm_num
  ring

theorem irrational_zeta_two : Irrational (π^2/6) := by
  exact irrational_pi_sq.div_natCast (m := 6) (by decide)

end
end IntegralMethods.Beukers

#print axioms IntegralMethods.Beukers.irrational_pi_sq
#print axioms IntegralMethods.Beukers.irrational_zeta_two
