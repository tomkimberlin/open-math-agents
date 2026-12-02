import Mathlib

noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal BoundedContinuousFunction
namespace OMA.MO85984.StrictFactor

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
variable (T : C(X,X))

/-- Probability distribution of the first n+1 points of an orbit. -/
noncomputable def empirical (n : ℕ) (x : X) : ProbabilityMeasure X :=
  ⟨(n + 1 : ℝ≥0∞)⁻¹ • ∑ k ∈ Finset.range (n + 1), Measure.dirac (T^[k] x),
    ⟨by
      simp [Measure.smul_apply, Measure.finsetSum_apply, ENNReal.inv_mul_cancel]⟩⟩

theorem integral_empirical (f : X →ᵇ ℝ) (n : ℕ) (x : X) :
    ∫ z, f z ∂(empirical T n x) = birkhoffAverage ℝ T f (n+1) x := by
  change (∫ z, f z ∂((n + 1 : ℝ≥0∞)⁻¹ • ∑ k ∈ Finset.range (n+1), Measure.dirac (T^[k] x))) = _
  rw [integral_smul_measure, integral_finsetSum_measure (fun k _ => f.integrable _)]
  simp [birkhoffAverage, birkhoffSum, ENNReal.toReal_inv, ENNReal.toReal_add]

/-- Pushing the empirical measure forward drops one endpoint and adds another,
so any weak limit of long empirical measures is invariant. -/
theorem empirical_limit_invariant {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) (x : ℕ → X)
    {ν : ProbabilityMeasure X}
    (hν : Tendsto (fun j => empirical T (φ j) (x j)) atTop (𝓝 ν)) :
    MeasurePreserving T ν ν := by
  refine ⟨T.continuous.measurable, ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_⟩
  rw [integral_map T.continuous.measurable.aemeasurable f.continuous.aestronglyMeasurable]
  have hbase := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hν f
  let g := f.compContinuous T
  have hnext := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hν g
  have hdiff := hnext.sub hbase
  have hzero : Tendsto (fun j => (∫ z, g z ∂(empirical T (φ j) (x j))) -
      ∫ z, f z ∂(empirical T (φ j) (x j))) atTop (𝓝 0) := by
    have hc : Tendsto (fun j => ((φ j : ℝ) + 1)⁻¹ * (2 * ‖f‖)) atTop (𝓝 0) := by
      have hab := (tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right atTop (1:ℝ) (tendsto_natCast_atTop_atTop.comp hφ))).mul_const (2*‖f‖)
      simpa using hab
    refine squeeze_zero_norm' ?_ hc
    filter_upwards with j
    rw [integral_empirical, integral_empirical]
    have hc' : birkhoffAverage ℝ T g (φ j + 1) (x j) =
        birkhoffAverage ℝ T f (φ j + 1) (T (x j)) := by
      simp only [birkhoffAverage, birkhoffSum, g, BoundedContinuousFunction.compContinuous_apply]
      congr 1
      apply Finset.sum_congr rfl
      intro k _
      exact congrArg f ((Function.Commute.refl (T : X → X)).iterate_right k (x j))
    rw [hc', birkhoffAverage_apply_sub_birkhoffAverage, norm_smul]
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    simp only [Nat.cast_add, Nat.cast_one]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (norm_sub_le _ _).trans (by linarith [f.norm_coe_le_norm (T^[φ j + 1] (x j)), f.norm_coe_le_norm (x j)])
  exact sub_eq_zero.mp (tendsto_nhds_unique hdiff hzero)

end OMA.MO85984.StrictFactor
