import EllipticPeriod

/-! Maclaurin expansion of the complete elliptic-integral period in the parameter
m, and a geometric truncation estimate. NIST DLMF 19.5.1 uses the modulus k,
with m = k². -/

open Real MeasureTheory Set Filter Finset
open scoped Topology Interval

namespace MO332387.Elliptic

noncomputable section

/-- The normalized central binomial coefficient, before squaring. -/
def b (n : ℕ) : ℝ := (n.centralBinom : ℝ) / 4^n

private lemma b_nonneg (n : ℕ) : 0 ≤ b n := by unfold b; positivity

private lemma b_le_one (n : ℕ) : b n ≤ 1 := by
  unfold b
  apply (div_le_iff₀ (by positivity)).mpr
  simpa using (show (n.centralBinom : ℝ) ≤ (4:ℝ)^n by exact_mod_cast Nat.centralBinom_le_four_pow n)

private lemma b_succ (n : ℕ) : b (n+1) = (2*n+1)/(2*n+2)*b n := by
  have hh : ((n:ℝ)+1)*((n+1).centralBinom : ℝ) = 2*(2*n+1)*(n.centralBinom : ℝ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ n
  unfold b
  rw [pow_succ]
  field_simp
  linear_combination 2 * hh

private lemma half_choose (n : ℕ) : Ring.choose (1/2+(n:ℝ)-1) n = b n := by
  induction n with
  | zero => simp [b]
  | succ n ih =>
    have hr := Ring.choose_smul_choose (1/2+((n+1:ℕ):ℝ)-1)
      (n := n+1) (k := 1) (by omega)
    simp only [Nat.choose_one_right, nsmul_eq_mul, Nat.cast_succ,
      Ring.choose_one_right, Nat.add_sub_cancel_right, Nat.cast_zero, zero_add] at hr
    rw [show 1/2+((n:ℝ)+1)-1-1=1/2+n-1 by ring, ih] at hr
    rw [b_succ, Nat.cast_succ]
    apply (mul_left_cancel₀ (a := (n:ℝ)+1) (by positivity))
    rw [hr]
    field_simp
    ring

private theorem kernel_series {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n : ℕ => b n*x^n) (1/Real.sqrt (1-x)) := by
  have hb : x ∈ Metric.eball (0:ℝ) 1 := by
    simpa [enorm_eq_nnnorm] using! hx
  have h := (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero (1/2)).hasSum_sub hb
  have hcoeff (n : ℕ) : Ring.choose (2⁻¹ + (n:ℝ) - 1) n = b n := by simpa using half_choose n
  simpa [hcoeff, Real.sqrt_eq_rpow,mul_comm] using h

private theorem sine_moment (n : ℕ) :
    (∫ t in (0:ℝ)..π/2, (sin t)^(2*n)) = (π/2)*b n := by
  induction n with
  | zero => simp [b]
  | succ n ih =>
    rw [show 2*(n+1)=2*n+2 by omega, integral_sin_pow, ih, b_succ]
    simp
    ring

private lemma term_bound (m t : ℝ) (n : ℕ) :
    ‖b n * m^n * (sin t)^(2*n)‖ ≤ |m|^n := by
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_pow, abs_of_nonneg (b_nonneg n)]
  have hs : |sin t|^(2*n) ≤ 1 := pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one _)
  calc
    _ ≤ 1 * |m|^n * 1 := by gcongr; exact b_le_one n
    _ = _ := by ring

/-- The actual normalized period has the central-binomial coefficient expansion. -/
theorem hasSum_normalized {m : ℝ} (hm : |m|<1) :
    HasSum (fun n : ℕ => (b n)^2*m^n) (normalized m) := by
  let F (n : ℕ) (t : ℝ) := b n * m^n * (sin t)^(2*n)
  have hgeo : Summable (fun n : ℕ => |m|^n) :=
    summable_geometric_of_lt_one (abs_nonneg _) hm
  have hi := intervalIntegral.hasSum_integral_of_dominated_convergence
    (F := F) (f := kernel m) (fun n _ => |m|^n) (a := 0) (b := π/2) (μ := volume)
    (fun n => (show Continuous (F n) by unfold F; fun_prop).aestronglyMeasurable)
    (fun n => ae_of_all _ (fun t _ => term_bound _ _ n))
    (ae_of_all _ (fun _ _ => hgeo))
    (intervalIntegrable_const)
    (ae_of_all _ (fun t _ => by
      have ht : |m * sin t^2| < 1 := by
        rw [abs_mul, abs_pow]
        exact (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one t))).trans_lt hm
      have h := kernel_series ht
      simp only [mul_pow, ← pow_mul] at h
      simpa [F,kernel,radical,mul_assoc] using h))
  have evalTerm (n : ℕ) : (∫ t in 0..π/2, F n t) = (π/2) * (b n^2*m^n) := by
    unfold F
    rw [intervalIntegral.integral_const_mul, sine_moment]
    ring
  rw [show (fun n => ∫ t in 0..π/2, F n t) = fun n => π/2*(b n^2*m^n) from funext evalTerm] at hi
  have res := hi.mul_left (2/π)
  have hpi : (2/π)*(π/2) = 1 := by field_simp [Real.pi_ne_zero]
  simpa only [←mul_assoc,hpi,one_mul,normalized,K] using res

/-- The displayed rational coefficients use the central binomial numbers explicitly. -/
theorem hasSum_centralBinom {m : ℝ} (hm : |m|<1) :
    HasSum (fun n : ℕ => ((2*n).choose n : ℝ)^2 / 16^n * m^n) (normalized m) := by
  convert! hasSum_normalized hm using 1
  funext n
  simp only [b, Nat.centralBinom_eq_two_mul_choose,div_pow]
  rw [←pow_mul, Nat.mul_comm n 2, pow_mul]
  norm_num

private theorem b_antitone : Antitone b := by
  apply antitone_nat_of_succ_le
  intro n
  rw [b_succ]
  exact mul_le_of_le_one_left (b_nonneg _) ((div_le_one (by positivity)).mpr (by linarith))

/-- Using the first N coefficients gives a sign-independent geometric tail bound. -/
theorem sharp_truncation_bound {m : ℝ} (hm : |m| < 1) (N : ℕ) :
    |normalized m - ∑ n ∈ range N, b n^2*m^n| ≤ b N^2 * (|m|^N / (1-|m|)) := by
  let A (n : ℕ) := b n^2*m^n
  let r := |m|
  have hr : 0 ≤ r := abs_nonneg _
  have hg : Summable (fun n : ℕ => r^n) := summable_geometric_of_lt_one hr hm
  have htail : Summable (fun n : ℕ => r^(n+N)) := (summable_nat_add_iff N).mpr hg
  have hb (n : ℕ) : ‖A n‖ ≤ r^n := by
    simp only [A,Real.norm_eq_abs,abs_mul,abs_pow,abs_of_nonneg (b_nonneg _)]
    exact mul_le_of_le_one_left (pow_nonneg hr _) (pow_le_one₀ (b_nonneg _) (b_le_one _))
  have hs (n : ℕ) : ‖A (n+N)‖ ≤ b N^2*r^(n+N) := by
    simp only [A,Real.norm_eq_abs,abs_mul, abs_pow,abs_of_nonneg (b_nonneg _)]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (b_nonneg _) (b_antitone (by omega : N ≤ n+N)) _) (pow_nonneg hr _)
  have habs : Summable (fun n : ℕ => ‖A (n+N)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => hb (n+N)) htail
  have hsum := hasSum_normalized hm
  have heq : normalized m - ∑ n ∈ range N, A n = ∑' n : ℕ, A (n+N) := by
    have h := hsum.summable.sum_add_tsum_nat_add N
    rw [hsum.tsum_eq] at h
    linarith
  change |normalized m - ∑ n ∈ range N, A n| ≤ b N^2*(r^N/(1-r))
  rw [heq, ←Real.norm_eq_abs]
  calc
    _ ≤ ∑' n : ℕ, ‖A (n+N)‖ := norm_tsum_le_tsum_norm habs
    _ ≤ ∑' n : ℕ, b N^2*r^(n+N) := habs.tsum_le_tsum hs (htail.mul_left _)
    _ = _ := by
      simp only [tsum_mul_left,pow_add,tsum_mul_right,tsum_geometric_of_abs_lt_one (by simpa [r] using hm : |r|<1)]
      ring

theorem truncation_bound {m : ℝ} (hm : |m| < 1) (N : ℕ) :
    |normalized m - ∑ n ∈ range N, b n^2*m^n| ≤ |m|^N / (1-|m|) :=
  (sharp_truncation_bound hm N).trans (mul_le_of_le_one_left
    (div_nonneg (pow_nonneg (abs_nonneg _) _) (sub_nonneg.mpr hm.le))
    (pow_le_one₀ (b_nonneg _) (b_le_one _)))

end

/-- A finite exact-rational algorithm. N is the number of retained terms. -/
def partialQ (q : ℚ) (N : ℕ) : ℚ := ∑ n ∈ range N, ((2*n).choose n : ℚ)^2 / 16^n * q^n

theorem rational_error {q : ℚ} (hq : |q| < 1) (N : ℕ) :
    |normalized (q:ℝ) - (partialQ q N : ℝ)| ≤ ((|q|^N / (1-|q|) : ℚ) : ℝ) := by
  have hr : |(q:ℝ)| < 1 := by exact_mod_cast hq
  have heq (n : ℕ) : b n^2 = ((2*n).choose n : ℝ)^2 /16^n := by
    simp only [b, Nat.centralBinom_eq_two_mul_choose,div_pow]
    rw [←pow_mul, Nat.mul_comm n 2,pow_mul]
    norm_num
  simpa only [partialQ,Rat.cast_sum,Rat.cast_mul,Rat.cast_div,Rat.cast_pow,Rat.cast_natCast,
    Rat.cast_ofNat,Rat.cast_sub,Rat.cast_one,Rat.cast_abs,heq] using truncation_bound hr N

/-- Four terms at the real parameter one quarter, including a rational absolute error. -/
theorem quarter_example :
    |normalized (1/4) - 17577/16384| ≤ 1225/3145728 := by
  have h := sharp_truncation_bound (m := 1/4) (by norm_num) 4
  norm_num [Finset.sum_range_succ,b,Nat.centralBinom,Nat.choose] at h ⊢
  exact h

end MO332387.Elliptic

#print axioms MO332387.Elliptic.hasSum_centralBinom
#print axioms MO332387.Elliptic.sharp_truncation_bound
#print axioms MO332387.Elliptic.truncation_bound
#print axioms MO332387.Elliptic.rational_error
#print axioms MO332387.Elliptic.quarter_example
