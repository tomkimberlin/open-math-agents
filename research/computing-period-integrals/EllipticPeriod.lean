import Mathlib

/-! A Picard–Fuchs calculation for Legendre's complete elliptic integral of the
first kind in the parameter m (the square of DLMF's modulus k). See NIST DLMF
19.2.4, 19.2.8 and 19.4.8. The substitution x = sin θ exhibits the algebraic
differential dx / sqrt((1-x²)(1-m*x²)). -/

open Real MeasureTheory Set Filter
open scoped Topology Interval

namespace MO332387.Elliptic

noncomputable section

def radical (m t : ℝ) := √(1-m*(sin t)^2)
def kernel (m t : ℝ) := 1 / radical m t
def first (m t : ℝ) := (sin t)^2 / (2*(radical m t)^3)
def second (m t : ℝ) := 3*(sin t)^4 / (4*(radical m t)^5)
def certificate (m t : ℝ) := sin t * cos t / (radical m t)^3
def K (m : ℝ) := ∫ t in 0..π/2, kernel m t

private theorem radicand_pos {m : ℝ} (hm : m < 1) (t : ℝ) : 0 < 1 - m*(sin t)^2 := by
  have hs := Real.sin_sq_le_one t
  by_cases hm0 : m ≤ 0
  · nlinarith [mul_nonpos_of_nonpos_of_nonneg hm0 (sq_nonneg (sin t))]
  · nlinarith [mul_nonneg (le_of_not_ge hm0) (sub_nonneg.mpr hs)]

private theorem radical_pos {m : ℝ} (hm : m < 1) (t : ℝ) : 0 < radical m t :=
  Real.sqrt_pos.mpr (radicand_pos hm t)

private theorem radical_sq {m : ℝ} (hm : m < 1) (t : ℝ) :
    (radical m t)^2 = 1-m*(sin t)^2 := Real.sq_sqrt (radicand_pos hm t).le

private theorem radical_dm {m : ℝ} (hm : m < 1) (t : ℝ) :
    HasDerivAt (fun z => radical z t) (-(sin t)^2 / (2*radical m t)) m := by
  unfold radical
  have h := ((hasDerivAt_const m (1 : ℝ)).sub ((hasDerivAt_id m).mul_const ((sin t)^2))).sqrt
    (radicand_pos hm t).ne'
  simpa using h

theorem kernel_dm {m : ℝ} (hm : m < 1) (t : ℝ) :
    HasDerivAt (fun z => kernel z t) (first m t) m := by
  have h := (hasDerivAt_const m (1 : ℝ)).div (radical_dm hm t) (radical_pos hm t).ne'
  convert! h using 1
  unfold first
  field_simp [(radical_pos hm t).ne']
  ring

theorem first_dm {m : ℝ} (hm : m < 1) (t : ℝ) :
    HasDerivAt (fun z => first z t) (second m t) m := by
  have hd := (radical_dm hm t).pow 3
  have h := (hasDerivAt_const m ((sin t)^2)).div (hd.const_mul 2)
    (mul_ne_zero (by norm_num : (2:ℝ) ≠ 0) (pow_ne_zero _ (radical_pos hm t).ne'))
  convert! h using 1
  unfold second
  simp only [Pi.pow_apply]
  field_simp [(radical_pos hm t).ne']
  ring

private theorem radical_dt {m : ℝ} (hm : m < 1) (t : ℝ) :
    HasDerivAt (radical m) (-(m*(sin t)*(cos t)) / radical m t) t := by
  unfold radical
  have h := ((hasDerivAt_const t (1:ℝ)).sub (((Real.hasDerivAt_sin t).pow 2).const_mul m)).sqrt
    (radicand_pos hm t).ne'
  convert! h using 1
  simp only [Pi.pow_apply,Pi.sub_apply]
  field_simp [(Real.sqrt_pos.mpr (radicand_pos hm t)).ne']
  ring

/-- The creative telescoping certificate, including its derivative in θ. -/
theorem certificate_dt {m : ℝ} (hm : m < 1) (t : ℝ) :
    HasDerivAt (certificate m)
      (-(4*m*(1-m)*second m t + 4*(1-2*m)*first m t - kernel m t)) t := by
  have hc := ((Real.hasDerivAt_sin t).mul (Real.hasDerivAt_cos t)).div ((radical_dt hm t).pow 3)
    (pow_ne_zero _ (radical_pos hm t).ne')
  convert! hc using 1
  unfold second first kernel
  have hs := radical_sq hm t
  have ht := Real.sin_sq_add_cos_sq t
  simp only [Pi.pow_apply,Pi.mul_apply]
  field_simp [(radical_pos hm t).ne']
  grind only

private def window : Set (ℝ × ℝ) := {p | p.1 < 1}
private theorem contRad : Continuous (fun p : ℝ × ℝ => radical p.1 p.2) := by
  unfold radical
  fun_prop

private theorem contKernel : ContinuousOn (fun p : ℝ × ℝ => kernel p.1 p.2) window :=
  continuousOn_const.div contRad.continuousOn (fun p hp => (radical_pos hp p.2).ne')

private theorem contFirst : ContinuousOn (fun p : ℝ × ℝ => first p.1 p.2) window := by
  apply (show Continuous (fun p : ℝ × ℝ => (sin p.2)^2) by fun_prop).continuousOn.div
    (continuousOn_const.mul (contRad.continuousOn.pow 3))
  intro p hp
  exact mul_ne_zero (by norm_num : (2:ℝ) ≠ 0) (pow_ne_zero _ (radical_pos hp p.2).ne')

private theorem contSecond : ContinuousOn (fun p : ℝ × ℝ => second p.1 p.2) window := by
  apply (show Continuous (fun p : ℝ × ℝ => 3*(sin p.2)^4) by fun_prop).continuousOn.div
    (continuousOn_const.mul (contRad.continuousOn.pow 5))
  intro p hp
  exact mul_ne_zero (by norm_num : (4:ℝ) ≠ 0) (pow_ne_zero _ (radical_pos hp p.2).ne')

private theorem slice {F : ℝ → ℝ → ℝ} (hF : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) window)
    {x : ℝ} (hx : x < 1) : Continuous (F x) := by
  rw [← continuousOn_univ]
  exact hF.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ _ => hx)

/-- Differentiation under the fixed interval integral. Joint continuity of the
derivative provides a uniform bound on a compact rectangle around m. -/
private theorem differentiate {F D : ℝ → ℝ → ℝ}
    (cF : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) window)
    (cD : ContinuousOn (fun p : ℝ × ℝ => D p.1 p.2) window)
    (hd : ∀ x < 1, ∀ t, HasDerivAt (fun z => F z t) (D x t) x) {m : ℝ} (hm : m<1) :
    HasDerivAt (fun x => ∫ t in 0..π/2, F x t) (∫ t in 0..π/2, D m t) m := by
  let s := Icc (m-1) ((m+1)/2)
  let b := π/2
  let μ := volume.restrict (Ioc 0 b)
  have h0b : (0:ℝ) ≤ b := by dsimp [b]; positivity
  have hs : s ∈ 𝓝 m := Icc_mem_nhds (by linarith) (by linarith)
  have hsub (x : ℝ) (hx : x ∈ s) : x < 1 := by
    have h := hx.2
    change x ≤ (m+1)/2 at h
    linarith
  have hcomp : IsCompact (s ×ˢ Icc 0 b) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨B,hB⟩ := hcomp.bddAbove_image (cD.norm.mono (fun p hp => hsub p.1 hp.1))
  change HasDerivAt (fun x => ∫ t in (0:ℝ)..b, F x t) (∫ t in (0:ℝ)..b, D m t) m
  simp only [intervalIntegral.integral_of_le h0b]
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (F := F) (F' := D)
    (bound := fun _ => B) hs ?_ ?_ ?_ ?_ ?_ ?_).2
  · filter_upwards [hs] with x hx
    exact (slice cF (hsub x hx)).aestronglyMeasurable
  · exact (slice cF hm).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  · exact (slice cD hm).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
    intro x hx
    exact hB ⟨(x,t),⟨hx,ht.1.le,ht.2⟩,rfl⟩
  · exact integrable_const _
  · exact ae_of_all _ (fun t x hx => hd _ (hsub x hx) t)

theorem hasDerivAt_K {m : ℝ} (hm : m < 1) :
    HasDerivAt K (∫ t in 0..π/2, first m t) m :=
  differentiate contKernel contFirst (fun _ h t => kernel_dm h t) hm

theorem hasDerivAt_deriv_K {m : ℝ} (hm : m < 1) :
    HasDerivAt (deriv K) (∫ t in 0..π/2, second m t) m := by
  apply (differentiate contFirst contSecond (fun _ h t => first_dm h t) hm).congr_of_eventuallyEq
  filter_upwards [gt_mem_nhds hm] with x hx
  exact (hasDerivAt_K hx).deriv

/-- The Gauss–Picard–Fuchs equation in the parameter m. -/
theorem picard_fuchs {m : ℝ} (hm : m < 1) :
    4*m*(1-m) * deriv (deriv K) m + 4*(1-2*m) * deriv K m - K m = 0 := by
  have c2 : Continuous (fun t => 4*m*(1-m)*second m t) := continuous_const.mul (slice contSecond hm)
  have c1 : Continuous (fun t => 4*(1-2*m)*first m t) := continuous_const.mul (slice contFirst hm)
  have c0 := slice contKernel hm
  have c := ((c2.add c1).sub c0).neg
  have ft := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := 0) (b := π/2) (f := certificate m)
    (f' := fun t => -(4*m*(1-m)*second m t+4*(1-2*m)*first m t-kernel m t))
    (fun t _ => certificate_dt hm t) (c.intervalIntegrable 0 (π/2))
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_sub
    (f := fun t => 4*m*(1-m)*second m t+4*(1-2*m)*first m t)
    ((c2.add c1).intervalIntegrable ..) (c0.intervalIntegrable ..),
    intervalIntegral.integral_add (c2.intervalIntegrable ..) (c1.intervalIntegrable ..),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at ft
  rw [(hasDerivAt_K hm).deriv, (hasDerivAt_deriv_K hm).deriv]
  simpa [certificate,K] using congrArg Neg.neg ft

theorem K_zero : K 0 = π/2 := by simp [K,kernel,radical]

theorem deriv_K_zero : deriv K 0 = π/8 := by
  rw [(hasDerivAt_K (by norm_num : (0:ℝ)<1)).deriv]
  have h : first 0 = fun t => (1/2 : ℝ)*(sin t)^2 := by
    funext t
    simp [first,radical]
    ring
  rw [h,intervalIntegral.integral_const_mul,integral_sin_sq]
  simp
  ring

/-- The hypergeometric normalization gives unit constant term. -/
def normalized (m : ℝ) := (2/π)*K m

theorem normalized_data : normalized 0 = 1 ∧ deriv normalized 0 = 1/4 := by
  have h : HasDerivAt normalized ((2/π)*(π/8)) 0 := by
    have hd := hasDerivAt_K (by norm_num : (0:ℝ)<1)
    exact deriv_K_zero ▸ ((hd.differentiableAt.hasDerivAt).const_mul (2/π))
  constructor
  · rw [normalized,K_zero]
    field_simp [Real.pi_ne_zero]
  · rw [h.deriv]
    field_simp [Real.pi_ne_zero]
    ring

end
end MO332387.Elliptic

#print axioms MO332387.Elliptic.picard_fuchs
#print axioms MO332387.Elliptic.K_zero
#print axioms MO332387.Elliptic.deriv_K_zero
#print axioms MO332387.Elliptic.normalized_data
