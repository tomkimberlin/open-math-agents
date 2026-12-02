import SmallPrefix
import LargePrefix

/-! Uniform relative comparison of the actual weighted offset prefix with its logarithmic
integer reference. Both endpoint regimes are included in a single eventual statement. -/
namespace PrimeShiftAggregate
noncomputable section
open Filter
open scoped Topology

/-- The estimate applies to every positive endpoint through four fifths of p simultaneously. -/
theorem inverse_cube_endpoint_of_asymptotic
    (lim : Tendsto (fun n : ℕ => (F n : ℝ)*Real.log n/n) atTop (𝓝 1))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : ℕ in atTop, ∀ A : ℕ, 1 ≤ A → 5*A ≤ 4*p →
      (1-ε) / Real.log p * (∑ u ∈ Finset.Icc 1 A, 1 / ((p : ℝ)-u)^3) ≤
        ∑ t ∈ offsetIndices A, 1 / ((p : ℝ)-offset t)^3 := by
  let δ : ℝ := min (ε/4) (1/4)
  have dpos : 0 < δ := lt_min (by positivity) (by norm_num)
  have d₁ : δ ≤ 1/4 := min_le_right _ _
  have de : δ ≤ ε/4 := min_le_left _ _
  have dlt : δ < 1 := lt_of_le_of_lt d₁ (by norm_num)
  have loss : 1-ε ≤ (1-δ)^4 := by
    have hh := one_add_mul_le_pow (show -2 ≤ -δ by linarith) 4
    norm_num at hh
    linarith
  filter_upwards [inverse_cube_small_prefix_of_asymptotic lim dpos dlt.le dlt,
    inverse_cube_large_prefix_of_asymptotic lim hε dpos,
    eventually_ge_atTop (2 : ℕ)] with p hs hl hp
  intro A Apos cut
  rcases le_total (A : ℝ) (δ*p) with small | large
  · have Ap : A < p := by omega
    have lp := Real.log_pos (show (1 : ℝ) < p by exact_mod_cast (show 1 < p by omega))
    have nonneg : 0 ≤ ∑ u ∈ Finset.Icc 1 A, 1 / ((p : ℝ)-u)^3 := by
      apply Finset.sum_nonneg
      intro u hu
      have pp : 0 < (p : ℝ)-u := sub_pos.mpr (by exact_mod_cast (Finset.mem_Icc.mp hu).2.trans_lt Ap)
      positivity
    calc
      _ ≤ (1-δ)^4 / Real.log p * (∑ u ∈ Finset.Icc 1 A, 1 / ((p : ℝ)-u)^3) :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right loss lp.le) nonneg
      _ = (1-δ) / Real.log p * (1-δ)^3 * (∑ u ∈ Finset.Icc 1 A, 1 / ((p : ℝ)-u)^3) := by ring
      _ ≤ _ := hs A Apos small
  · exact hl A large cut

theorem inverse_cube_endpoint_of_PNT (pnt : PrimeNumberTheoremInput) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : ℕ in atTop, ∀ A : ℕ, 1 ≤ A → 5*A ≤ 4*p →
      (1-ε) / Real.log p * (∑ u ∈ Finset.Icc 1 A, 1 / ((p : ℝ)-u)^3) ≤
        ∑ t ∈ offsetIndices A, 1 / ((p : ℝ)-offset t)^3 :=
  inverse_cube_endpoint_of_asymptotic (F_asymptotic_of_PNT pnt) hε

#print axioms inverse_cube_endpoint_of_asymptotic
#print axioms inverse_cube_endpoint_of_PNT

end
end PrimeShiftAggregate
