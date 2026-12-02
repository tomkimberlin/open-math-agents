import Empirical

/-!
# Unique ergodicity passes to continuous factors

The empirical measures and their weak-limit invariance are from the earlier
Left to Solve contribution for MathOverflow 85984. Compactness of the space of
probability measures upgrades this invariance to convergence under uniqueness,
even when the initial point varies with the averaging time. The factor argument
uses surjectivity pointwise and integrates the resulting orbit averages against
an arbitrary invariant probability on the factor.
-/

noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal BoundedContinuousFunction
namespace OMA.MO85984.StrictFactor

variable {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]

/-- In a uniquely ergodic compact metric system all long orbit segments have the
same limiting law, including segments whose starting point depends on their length. -/
theorem tendsto_empirical_of_unique (T : C(X,X)) (μ : ProbabilityMeasure X)
    (huniq : ∀ ν : ProbabilityMeasure X, MeasurePreserving T ν ν → ν = μ)
    (x : ℕ → X) : Tendsto (fun n => empirical T n (x n)) atTop (𝓝 μ) := by
  apply Filter.tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨ν, ks, hks, hν⟩ := CompactSpace.tendsto_subseq (fun n => empirical T (ns n) (x (ns n)))
  have hinv := empirical_limit_invariant T (hns.comp hks.tendsto_atTop)
    (fun j => x (ns (ks j))) hν
  exact ⟨ks, huniq ν hinv ▸ hν⟩

omit [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] in
private theorem continuous_average (S : C(Y,Y)) (f : Y →ᵇ ℝ) (n : ℕ) :
    Continuous (birkhoffAverage ℝ S f n) := by
  unfold birkhoffAverage birkhoffSum
  simp only [smul_eq_mul]
  exact continuous_const.mul (continuous_finsetSum _ fun k _ => f.continuous.comp (S.continuous.iterate k))

/-- For each bounded continuous real observable, orbit averages converge uniformly
to its integral against the unique invariant probability. -/
theorem tendstoUniformly_birkhoffAverage_of_unique (T : C(X,X)) (μ : ProbabilityMeasure X)
    (huniq : ∀ ν : ProbabilityMeasure X, MeasurePreserving T ν ν → ν = μ) (f : X →ᵇ ℝ) :
    TendstoUniformly (fun n x => birkhoffAverage ℝ T f (n+1) x) (fun _ => ∫ z, f z ∂μ) atTop := by
  let c := ∫ z, f z ∂μ
  have hX : (Set.univ : Set X).Nonempty := nonempty_of_measure_ne_zero (μ := μ.toMeasure) (by simp)
  have hp (n : ℕ) : ∃ x : X, ∀ y : X, dist c (birkhoffAverage ℝ T f (n+1) y) ≤
      dist c (birkhoffAverage ℝ T f (n+1) x) := by
    obtain ⟨x, _, hx⟩ := isCompact_univ.exists_isMaxOn hX
      ((continuous_const (y := c)).dist (continuous_average T f (n+1))).continuousOn
    exact ⟨x, fun y => (isMaxOn_iff.mp hx) y (Set.mem_univ y)⟩
  choose x hx using hp
  have hlim := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
    (tendsto_empirical_of_unique T μ huniq x) f
  simp_rw [integral_empirical] at hlim
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp hlim ε hε] with n hn y
  exact (hx n y).trans_lt (by simpa [c, dist_comm] using hn)

omit [CompactSpace Y] in
private theorem integral_average (S : C(Y,Y)) (ν : ProbabilityMeasure Y)
    (hν : MeasurePreserving S ν ν) (f : Y →ᵇ ℝ) (n : ℕ) :
    ∫ y, birkhoffAverage ℝ S f (n+1) y ∂ν = ∫ y, f y ∂ν := by
  have hi (k : ℕ) : Integrable (fun y => f (S^[k] y)) ν :=
    ((hν.iterate k).integrable_comp f.continuous.aestronglyMeasurable).2 (f.integrable _)
  have heq (k : ℕ) : ∫ y, f (S^[k] y) ∂ν = ∫ y, f y ∂ν := by
    rw [← integral_map (hν.iterate k).measurable.aemeasurable f.continuous.aestronglyMeasurable,
        (hν.iterate k).map_eq]
  simp only [birkhoffAverage, birkhoffSum, smul_eq_mul]
  rw [integral_const_mul, integral_finsetSum _ (fun k _ => hi k)]
  simp [heq, nsmul_eq_mul]
  field_simp

/-- A continuous surjective factor of a uniquely ergodic compact metric system
has exactly one invariant probability, the pushforward of the original one. -/
theorem unique_invariant_factor (T : C(X,X)) (S : C(Y,Y)) (π : C(X,Y))
    (hπ : Function.Surjective π) (hcomm : Function.Semiconj π T S)
    (μ : ProbabilityMeasure X) (hμ : MeasurePreserving T μ μ)
    (huniq : ∀ ν : ProbabilityMeasure X, MeasurePreserving T ν ν → ν = μ) :
    let m := μ.map π.continuous.measurable.aemeasurable
    MeasurePreserving S m m ∧
      ∀ ν : ProbabilityMeasure Y, MeasurePreserving S ν ν → ν = m := by
  dsimp only
  constructor
  · refine ⟨S.continuous.measurable, ?_⟩
    change Measure.map S (Measure.map π μ) = Measure.map π μ
    rw [Measure.map_map S.continuous.measurable π.continuous.measurable,
      ← hcomm.comp_eq, ← Measure.map_map π.continuous.measurable T.continuous.measurable, hμ.map_eq]
  · intro ν hν
    apply ProbabilityMeasure.toMeasure_injective
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro f
    let g := f.compContinuous π
    have hlim (y : Y) : Tendsto (fun n => birkhoffAverage ℝ S f (n+1) y) atTop
        (𝓝 (∫ z, g z ∂μ)) := by
      obtain ⟨x, rfl⟩ := hπ y
      have ht := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
        (tendsto_empirical_of_unique T μ huniq (fun _ => x)) g
      convert ht using 1
      ext n
      rw [integral_empirical]
      unfold birkhoffAverage birkhoffSum
      congr 1
      apply Finset.sum_congr rfl
      intro k _
      exact congrArg f ((hcomm.iterate_right k) x).symm
    have havg (n : ℕ) (y : Y) : ‖birkhoffAverage ℝ S f (n+1) y‖ ≤ ‖f‖ := by
      rw [← integral_empirical]
      simpa using norm_integral_le_of_norm_le_const (μ := (empirical S n y).toMeasure)
        (Filter.Eventually.of_forall fun z => f.norm_coe_le_norm z)
    have hdom := tendsto_integral_of_dominated_convergence (μ := ν.toMeasure)
      (F := fun n y => birkhoffAverage ℝ S f (n+1) y) (f := fun _ => ∫ z, g z ∂μ)
      (fun _ => ‖f‖) (fun n => (continuous_average S f _).aestronglyMeasurable)
      (integrable_const _) (fun n => .of_forall (havg n)) (.of_forall hlim)
    simp only [integral_average S ν hν, integral_const, probReal_univ, one_smul] at hdom
    rw [ProbabilityMeasure.toMeasure_map, integral_map π.continuous.measurable.aemeasurable
      f.continuous.aestronglyMeasurable]
    exact tendsto_nhds_unique tendsto_const_nhds hdom

/-- Existence and uniqueness of an invariant probability passes to a continuous
surjective factor that intertwines the two dynamics. -/
theorem existsUnique_invariant_factor (T : C(X, X)) (S : C(Y, Y)) (π : C(X, Y))
    (hπ : Function.Surjective π) (hcomm : Function.Semiconj π T S)
    (h : ∃! μ : ProbabilityMeasure X, MeasurePreserving T μ μ) :
    ∃! ν : ProbabilityMeasure Y, MeasurePreserving S ν ν := by
  obtain ⟨μ, hμ, huniq⟩ := h
  obtain ⟨hm, hmuniq⟩ := unique_invariant_factor T S π hπ hcomm μ hμ huniq
  exact ⟨_, hm, hmuniq⟩

end OMA.MO85984.StrictFactor
