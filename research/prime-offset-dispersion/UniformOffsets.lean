import ConditionalPNT

/-! Uniform integer-endpoint CDF asymptotics from an ordinary normalized
counting asymptotic. The proof uses log(p/u) ≤ p/u. -/
namespace PrimeShiftAggregate
noncomputable section
open Filter
open scoped Topology

/-- The change of logarithmic scale has a uniformly bounded cost. -/
theorem log_scale_error {p u y : ℝ} (hu : 0<u) (hup : u≤p) (hy : 0≤y) :
    |y*Real.log p/p - u/p| ≤ |y*Real.log u/u-1| + y/u := by
  have hp := hu.trans_le hup
  have hw : 0≤u/p := div_nonneg hu.le hp.le
  have hle : u/p≤1 := (div_le_one hp).mpr hup
  have hl : 0≤Real.log (p/u) := Real.log_nonneg ((one_le_div hu).mpr hup)
  have hz : 0≤y*Real.log (p/u)/p := by positivity
  have hz' : y*Real.log (p/u)/p ≤ y/u := by
    calc
      _ ≤ y*(p/u)/p := by gcongr; exact Real.log_le_self (by positivity)
      _ = _ := by field_simp
  have iden : y*Real.log p/p-u/p = (u/p)*(y*Real.log u/u-1) + y*Real.log (p/u)/p := by
    rw [Real.log_div hp.ne' hu.ne']
    field_simp
    ring
  rw [iden]
  calc
    _ ≤ |(u/p)*(y*Real.log u/u-1)| + |y*Real.log (p/u)/p| := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_mul,abs_of_nonneg hw,abs_of_nonneg hz]
      exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) hle) hz'

/-- Uniformity for all 0≤u≤p, with no monotonicity assumption on the input
count f. The finitely many small indices are controlled separately. -/
theorem uniform_cdf_of_asymptotic (f : ℕ → ℝ) (hf : ∀ n, 0≤f n)
    (hnorm : Tendsto (fun n : ℕ => f n*Real.log n/n) atTop (𝓝 1))
    {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ p : ℕ in atTop, ∀ u ≤ p, |f u*Real.log p/p-(u:ℝ)/p| < ε := by
  have hnat := tendsto_natCast_atTop_atTop (R := ℝ)
  have hlog := Real.tendsto_log_atTop.comp hnat
  have hdens : Tendsto (fun n : ℕ => f n/n) atTop (𝓝 0) := by
    apply (hnorm.div_atTop hlog).congr'
    filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
    have hl := (Real.log_pos (show (1:ℝ)<n by exact_mod_cast (show 1<n by omega))).ne'
    change f n*Real.log n/n /Real.log n = f n/n
    field_simp
  have hlarge : ∀ᶠ u : ℕ in atTop,
      |f u*Real.log u/u-1| < ε/2 ∧ f u/u < ε/2 ∧ 0 < u := by
    have h₁ := Metric.tendsto_nhds.mp hnorm (ε/2) (by positivity)
    have h₂ := hdens.eventually_lt_const (show 0<ε/2 by positivity)
    filter_upwards [h₁,h₂,eventually_gt_atTop (0:ℕ)] with u h₁ h₂ hu
    exact ⟨by simpa [Real.dist_eq] using h₁,h₂,hu⟩
  obtain ⟨K,hK⟩ := eventually_atTop.mp hlarge
  have hlogdiv : Tendsto (fun p : ℕ => Real.log p/p) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp hnat
  have hsmall : ∀ᶠ p : ℕ in atTop, ∀ u ∈ Finset.range K,
      |f u*Real.log p/p-(u:ℝ)/p| < ε := by
    rw [Filter.eventually_all_finset]
    intro u _
    have hlim := (hlogdiv.const_mul (f u)).sub
      (show Tendsto (fun p : ℕ => (u:ℝ)/p) atTop (𝓝 0) from tendsto_const_nhds.div_atTop hnat)
    have hlim' : Tendsto (fun p : ℕ => f u*Real.log p/p-(u:ℝ)/p) atTop (𝓝 0) := by
      simpa [mul_div_assoc] using hlim
    simpa [Real.dist_eq] using Metric.tendsto_nhds.mp hlim' ε hε
  filter_upwards [hsmall] with p hp
  intro u hu
  by_cases hk : K≤u
  · obtain ⟨he,hd,hpos⟩ := hK u hk
    exact (log_scale_error (by exact_mod_cast hpos) (by exact_mod_cast hu) (hf u)).trans_lt (by linarith)
  · exact hp u (Finset.mem_range.mpr (by omega))

theorem uniform_offsets_of_PNT (pnt : PrimeNumberTheoremInput) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ p : ℕ in atTop, ∀ u ≤ p, |(F u:ℝ)*Real.log p/p-(u:ℝ)/p| < ε :=
  uniform_cdf_of_asymptotic (fun n => (F n:ℝ)) (fun _ => Nat.cast_nonneg _) (F_asymptotic_of_PNT pnt) hε

/-- The uniform estimate in the units of the absolute counting error used
by the finite Abel theorem. -/
theorem uniform_offset_error (pnt : PrimeNumberTheoremInput) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ p : ℕ in atTop, ∀ u ≤ p,
      |(F u:ℝ) - (1 / Real.log p)*u| ≤ ε*p/Real.log p := by
  filter_upwards [uniform_offsets_of_PNT pnt hε,eventually_ge_atTop (2:ℕ)] with p hp h₂
  intro u hu
  have hpr : (1:ℝ)<p := by exact_mod_cast (show 1<p by omega)
  have hl := Real.log_pos hpr
  have hpp : (0:ℝ)<p := by linarith
  have heq : (F u:ℝ)-(1/Real.log p)*u =
      ((F u:ℝ)*Real.log p/p-(u:ℝ)/p)*((p:ℝ)/Real.log p) := by
    field_simp
  rw [heq,abs_mul,abs_of_nonneg (div_nonneg hpp.le hl.le)]
  simpa only [mul_div_assoc] using
    (mul_le_mul_of_nonneg_right (hp u hu).le (div_nonneg hpp.le hl.le))

/-- Small endpoints have a relative lower count as well: log u ≤ log p
at large u, and the positive count at finitely many small u suffices. -/
theorem uniform_lower_offset_count (pnt : PrimeNumberTheoremInput) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ p : ℕ in atTop, ∀ u : ℕ, 1≤u → u≤p → (1-ε)*u ≤ (F u:ℝ)*Real.log p := by
  have hlarge := (F_asymptotic_of_PNT pnt).eventually_const_lt (show 1-ε<1 by linarith)
  obtain ⟨K,hK⟩ := eventually_atTop.mp hlarge
  have lg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [lg.eventually_ge_atTop (K:ℝ),eventually_ge_atTop (1:ℕ)] with p hp hp₁
  intro u hu hup
  have hur : (0:ℝ)<u := by exact_mod_cast (show 0<u by omega)
  by_cases hk : K≤u
  · have hh := (lt_div_iff₀ hur).mp (hK u hk)
    exact hh.le.trans (mul_le_mul_of_nonneg_left (Real.log_le_log hur (by exact_mod_cast hup)) (Nat.cast_nonneg _))
  · have hF : 0<F u := Finset.card_pos.mpr ⟨1,mem_offsetIndices.mpr ⟨le_rfl,by simpa only [offset_one] using hu⟩⟩
    have hlog : 0≤Real.log p := Real.log_nonneg (by exact_mod_cast hp₁)
    have hf' : (1:ℝ)≤F u := by exact_mod_cast hF
    have hu' : (u:ℝ) ≤ K := by exact_mod_cast (show u≤K by omega)
    calc
      _ ≤ (u:ℝ) := by nlinarith [mul_nonneg hε.le hur.le]
      _ ≤ Real.log p := hu'.trans hp
      _ ≤ (F u:ℝ)*Real.log p := le_mul_of_one_le_left hlog hf'

end
end PrimeShiftAggregate
