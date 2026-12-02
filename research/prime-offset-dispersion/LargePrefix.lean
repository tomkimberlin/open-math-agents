import UniformOffsets
import WeightedOffsets

/-! Uniform lower comparison for inverse-cube weights at all large endpoints
δp ≤ A ≤ 4p/5. -/
namespace PrimeShiftAggregate
noncomputable section
open Filter
open scoped Topology

theorem integer_mass_lower {A p : ℕ} (hA : A<p) :
    (A:ℝ)/(p:ℝ)^3 ≤ ∑ u ∈ Finset.Icc 1 A, 1/((p:ℝ)-u)^3 := by
  calc
    _ = ∑ _u ∈ Finset.Icc 1 A, 1/(p:ℝ)^3 := by simp [div_eq_mul_inv]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro u hu
      have hu' : u<p := (Finset.mem_Icc.mp hu).2.trans_lt hA
      have hr : 0<(p:ℝ)-u := sub_pos.mpr (by exact_mod_cast hu')
      apply one_div_le_one_div_of_le (pow_pos hr 3)
      exact pow_le_pow_left₀ hr.le (sub_le_self _ (Nat.cast_nonneg _)) _

theorem inverse_cube_large_prefix_of_asymptotic
    (lim : Tendsto (fun n : ℕ => (F n : ℝ)*Real.log n/n) atTop (𝓝 1))
    {ε δ : ℝ} (hε : 0<ε) (hδ : 0<δ) :
    ∀ᶠ p : ℕ in atTop, ∀ A : ℕ, δ*(p:ℝ) ≤ A → 5*A ≤ 4*p →
      (1-ε)/Real.log p*(∑ u ∈ Finset.Icc 1 A, 1/((p:ℝ)-u)^3) ≤
        ∑ t ∈ offsetIndices A, 1/((p:ℝ)-offset t)^3 := by
  let r := ε*δ/250
  have hr : 0<r := by dsimp [r]; positivity
  have hCDF := uniform_cdf_of_asymptotic (fun n => (F n:ℝ)) (fun _ => Nat.cast_nonneg _) lim hr
  filter_upwards [hCDF,eventually_ge_atTop (2:ℕ)] with p hCDF hp
  intro A hlarge hcut
  have hp' : (0:ℝ)<p := by exact_mod_cast (show 0<p by omega)
  have hlog : 0<Real.log p := Real.log_pos (by exact_mod_cast (show 1<p by omega))
  have hA : A<p := by omega
  have herr (u : ℕ) (hu : u≤A) :
      |(F u:ℝ)-(1/Real.log p)*u| ≤ r*p/Real.log p := by
    have heq : (F u:ℝ)-(1/Real.log p)*u =
        ((F u:ℝ)*Real.log p/p - (u:ℝ)/p)*((p:ℝ)/Real.log p) := by field_simp
    rw [heq,abs_mul,abs_of_nonneg (div_nonneg hp'.le hlog.le)]
    simpa only [mul_div_assoc] using
      mul_le_mul_of_nonneg_right (hCDF u (hu.trans hA.le)).le (div_nonneg hp'.le hlog.le)
  let U := ∑ u ∈ Finset.Icc 1 A, 1/((p:ℝ)-u)^3
  let V := ∑ t ∈ offsetIndices A, 1/((p:ℝ)-offset t)^3
  have err : |V-(1/Real.log p)*U| ≤ 250*(r*p/Real.log p)/(p:ℝ)^3 :=
    inverse_cube_offset_discrepancy (by omega) hcut herr
  have low : δ*p/(p:ℝ)^3 ≤ U :=
    (div_le_div_of_nonneg_right hlarge (by positivity)).trans (integer_mass_lower hA)
  have comp : 250*(r*p/Real.log p)/(p:ℝ)^3 ≤ (ε/Real.log p)*U := by
    calc
      _ = (ε/Real.log p)*(δ*p/(p:ℝ)^3) := by dsimp [r]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left low (div_nonneg hε.le hlog.le)
  have lower := (abs_le.mp (err.trans comp)).1
  change (1-ε)/Real.log p*U ≤ V
  rw [sub_div,sub_mul]
  linarith only [lower]

end
end PrimeShiftAggregate
