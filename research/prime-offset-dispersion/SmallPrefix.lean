import ConditionalPNT

/-! Uniform lower estimates near the small endpoint, retaining every prime-offset index. -/
namespace PrimeShiftAggregate
noncomputable section
open Filter
open scoped Topology

/-- For all positive prefix lengths up to the upper endpoint, the asymptotic for F gives
the same lower estimate with the logarithm of the upper endpoint in its denominator. -/
theorem uniform_F_lower_of_asymptotic
    (lim : Tendsto (fun n : ℕ => (F n : ℝ) * Real.log n / n) atTop (𝓝 1))
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ p : ℕ in atTop, ∀ A, 1 ≤ A → A ≤ p →
      (1 - ε) * A / Real.log p ≤ (F A : ℝ) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (lim.eventually_const_lt (show 1-ε < 1 by linarith))
  have logtop := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [logtop.eventually_ge_atTop (N : ℝ), eventually_ge_atTop (2 : ℕ)] with p hp hp₂
  change (N : ℝ) ≤ Real.log p at hp
  have lp : 0 < Real.log p := Real.log_pos (by exact_mod_cast (show 1 < p by omega))
  intro A Apos Ap
  have ar : 0 < (A : ℝ) := by exact_mod_cast Apos
  apply (div_le_iff₀ lp).mpr
  by_cases large : N ≤ A
  · have est := (lt_div_iff₀ ar).mp (hN A large)
    exact est.le.trans (mul_le_mul_of_nonneg_left
      (Real.log_le_log ar (by exact_mod_cast Ap)) (by positivity))
  · have fA : (1 : ℕ) ≤ F A := rank_le_F (mem_offsetIndices.mpr
      ⟨le_rfl, (show offset 1 ≤ A by simpa [offset_one] using Apos)⟩)
    calc
      (1-ε) * A ≤ A := by nlinarith [mul_nonneg hε.le ar.le]
      _ ≤ (N : ℝ) := by exact_mod_cast (show A ≤ N by omega)
      _ ≤ Real.log p := hp
      _ ≤ (F A : ℝ) * Real.log p := by
        simpa using mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ F A by exact_mod_cast fA) lp.le

/-- The two monotone endpoint estimates before any asymptotic reasoning. -/
theorem inverse_cube_endpoint_bounds {p A : ℕ} (h : A < p) :
    (F A : ℝ) / (p : ℝ)^3 ≤ ∑ t ∈ offsetIndices A, 1 / ((p : ℝ) - offset t)^3 ∧
    (∑ u ∈ Finset.Icc 1 A, 1 / ((p : ℝ) - u)^3) ≤ (A : ℝ) / ((p : ℝ) - A)^3 := by
  have hpos {u : ℕ} (hu : u ≤ A) : 0 < (p : ℝ)-u :=
    sub_pos.mpr (by exact_mod_cast hu.trans_lt h)
  constructor
  · calc
      _ = ∑ _t ∈ offsetIndices A, 1 / (p : ℝ)^3 := by simp [F, div_eq_mul_inv]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro t ht
        have hu := (mem_offsetIndices.mp ht).2
        exact one_div_le_one_div_of_le (pow_pos (hpos hu) _) <|
          pow_le_pow_left₀ (hpos hu).le (sub_le_self _ (Nat.cast_nonneg _)) _
  · calc
      _ ≤ ∑ _u ∈ Finset.Icc 1 A, 1 / ((p : ℝ)-A)^3 := by
        apply Finset.sum_le_sum
        intro u hu
        have ule := (Finset.mem_Icc.mp hu).2
        exact one_div_le_one_div_of_le (pow_pos (hpos le_rfl) _) <|
          pow_le_pow_left₀ (hpos le_rfl).le (sub_le_sub_left (by exact_mod_cast ule) _) _
      _ = _ := by simp [div_eq_mul_inv]

/-- For A at most δp, the change of inverse-cube weights costs at most (1-δ)⁻³.
The estimate includes the full discrete prefix for every sufficiently large p. -/
theorem inverse_cube_small_prefix_of_asymptotic
    (lim : Tendsto (fun n : ℕ => (F n : ℝ) * Real.log n / n) atTop (𝓝 1))
    {ε δ : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) (hδ : δ < 1) :
    ∀ᶠ p : ℕ in atTop, ∀ A : ℕ, 1 ≤ A → (A : ℝ) ≤ δ * p →
    (1-ε) / Real.log p * (1-δ)^3 * (∑ u ∈ Finset.Icc 1 A, 1 / ((p : ℝ)-u)^3) ≤
      ∑ t ∈ offsetIndices A, 1 / ((p : ℝ)-offset t)^3 := by
  filter_upwards [uniform_F_lower_of_asymptotic lim hε, eventually_ge_atTop (2 : ℕ)] with p hp hp₂
  intro A Apos cut
  have pr : 0 < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  have lp : 0 < Real.log p := Real.log_pos (by exact_mod_cast (show 1 < p by omega))
  have Ap : A < p := by
    exact_mod_cast cut.trans_lt (show δ * (p : ℝ) < p by nlinarith)
  obtain ⟨lower, upper⟩ := inverse_cube_endpoint_bounds Ap
  have sep : 0 < (p : ℝ)-A := sub_pos.mpr (by exact_mod_cast Ap)
  have scale : (1-δ)*(p : ℝ) ≤ (p : ℝ)-A := by linarith
  have rat : (1-δ)^3 / ((p : ℝ)-A)^3 ≤ 1 / (p : ℝ)^3 := by
    apply (div_le_div_iff₀ (pow_pos sep _) (pow_pos pr _)).mpr
    rw [one_mul, ← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (by linarith) pr.le) scale _
  have core : (1-δ)^3 * (∑ u ∈ Finset.Icc 1 A, 1 / ((p : ℝ)-u)^3) ≤ A/(p : ℝ)^3 := by
    calc
      _ ≤ (1-δ)^3 * ((A : ℝ) / ((p : ℝ)-A)^3) :=
        mul_le_mul_of_nonneg_left upper (pow_nonneg (by linarith) _)
      _ = (A : ℝ) * ((1-δ)^3 / ((p : ℝ)-A)^3) := by ring
      _ ≤ (A : ℝ) * (1 / (p : ℝ)^3) := mul_le_mul_of_nonneg_left rat (Nat.cast_nonneg _)
      _ = _ := by ring
  calc
    _ = (1-ε) / Real.log p * ((1-δ)^3 * (∑ u ∈ Finset.Icc 1 A, 1 / ((p : ℝ)-u)^3)) := by ring
    _ ≤ (1-ε) / Real.log p * (A/(p : ℝ)^3) :=
      mul_le_mul_of_nonneg_left core (div_nonneg (by linarith) lp.le)
    _ = ((1-ε) * A / Real.log p) / (p : ℝ)^3 := by ring
    _ ≤ (F A : ℝ) / (p : ℝ)^3 := div_le_div_of_nonneg_right (hp A Apos Ap.le) (by positivity)
    _ ≤ _ := lower

#print axioms uniform_F_lower_of_asymptotic
#print axioms inverse_cube_endpoint_bounds
#print axioms inverse_cube_small_prefix_of_asymptotic

end
end PrimeShiftAggregate
