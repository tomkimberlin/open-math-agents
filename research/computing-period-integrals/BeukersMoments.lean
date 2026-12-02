import Mathlib

open MeasureTheory Set Filter Topology Real
open scoped BigOperators

namespace IntegralMethods.Beukers

/-- Lebesgue measure on the open unit square; its discarded boundary has measure zero. -/
noncomputable abbrev square : Measure (ℝ × ℝ) :=
  (volume.prod volume).restrict (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)

noncomputable def kernel (r s : ℕ) (z : ℝ × ℝ) : ℝ := z.1 ^ r * z.2 ^ s / (1 - z.1 * z.2)

noncomputable def moment (r s : ℕ) : ℝ := ∫ z, kernel r s z ∂square

noncomputable def term (r s j : ℕ) : ℝ := 1 / (((j : ℝ) + r + 1) * ((j : ℝ) + s + 1))

private def monomial (r s : ℕ) (z : ℝ × ℝ) : ℝ := z.1 ^ r * z.2 ^ s

private theorem monomial_integrable (r s : ℕ) : Integrable (monomial r s) square := by
  rw [square, ← Measure.prod_restrict]
  have h (k : ℕ) : IntegrableOn (fun x : ℝ => x ^ k) (Ioo 0 1) volume :=
    ((continuous_id.pow k).integrableOn_Icc).mono_set Ioo_subset_Icc_self
  exact (h r).mul_prod (h s)

private theorem monomial_integral (r s : ℕ) :
    ∫ z, monomial r s z ∂square = 1 / ((r : ℝ) + 1) * (1 / ((s : ℝ) + 1)) := by
  have h (k : ℕ) : ∫ x in Ioo (0 : ℝ) 1, x ^ k = 1 / ((k : ℝ) + 1) := by
    rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      integral_pow]
    simp
  change (∫ z in Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, z.1 ^ r * z.2 ^ s ∂volume.prod volume) = _
  rw [setIntegral_prod_mul (fun x : ℝ => x ^ r) (fun x : ℝ => x ^ s), h, h]

private theorem ae_square : ∀ᵐ z ∂square, z ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 :=
  ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)

private theorem terms_summable (r s : ℕ) : Summable (term r s) := by
  have h := (summable_nat_add_iff 1).2 hasSum_zeta_two.summable
  apply Summable.of_nonneg_of_le (fun j => by unfold term; positivity) _ h
  intro j
  simp only [term, Nat.cast_add, Nat.cast_one]
  apply one_div_le_one_div_of_le (by positivity)
  have hr : (j : ℝ) + 1 ≤ j + r + 1 := by linarith [Nat.cast_nonneg (α := ℝ) r, Nat.cast_nonneg (α := ℝ) s]
  have hs : (j : ℝ) + 1 ≤ j + s + 1 := by linarith [Nat.cast_nonneg (α := ℝ) r, Nat.cast_nonneg (α := ℝ) s]
  rw [sq]
  exact mul_le_mul hr hs (by positivity) (by positivity)

theorem moment_hasSum (r s : ℕ) : HasSum (term r s) (moment r s) := by
  let F := fun (j : ℕ) => monomial (r + j) (s + j)
  have hI (j : ℕ) : ∫ z, F j z ∂square = term r s j := by
    rw [monomial_integral]
    simp only [term, Nat.cast_add]
    simp only [one_div, mul_inv_rev, add_comm (r : ℝ) (j : ℝ), add_comm (s : ℝ) (j : ℝ)]
    ring
  have hn (j : ℕ) : ∫ z, ‖F j z‖ ∂square = term r s j := by
    rw [← hI]
    apply integral_congr_ae
    filter_upwards [ae_square] with z hz
    have hx := hz.1.1
    have hy := hz.2.1
    dsimp [F, monomial]
    exact Real.norm_of_nonneg (by positivity)
  have h := hasSum_integral_of_summable_integral_norm
    (fun j => monomial_integrable (r + j) (s + j))
    (show Summable (fun j => ∫ z, ‖F j z‖ ∂square) by
      simpa only [hn] using terms_summable r s)
  have hp : (fun z => ∑' j, F j z) =ᵐ[square] kernel r s := by
    filter_upwards [ae_square] with z hz
    have hx := hz.1.1
    have hy := hz.2.1
    have hxy : z.1 * z.2 < 1 := mul_lt_one_of_nonneg_of_lt_one_right hz.1.2.le hy.le hz.2.2
    have hg := (hasSum_geometric_of_lt_one (mul_nonneg hx.le hy.le) hxy).mul_left
      (z.1 ^ r * z.2 ^ s)
    have hh : HasSum (fun j => F j z) (kernel r s z) := by
      rw [kernel, div_eq_mul_inv]
      apply hg.congr_fun
      intro j
      dsimp [F, monomial]
      rw [pow_add, pow_add, mul_pow]
      ring
    exact hh.tsum_eq
  change HasSum (term r s) (∫ z, kernel r s z ∂square)
  rw [← integral_congr_ae hp]
  exact h.congr_fun (fun j => (hI j).symm)

theorem integrable_kernel (r s : ℕ) : Integrable (kernel r s) square := by
  by_contra h
  have hs := moment_hasSum r s
  have hp : 0 < ∑' j, term r s j :=
    hs.summable.tsum_pos (fun j => by unfold term; positivity) (0 : ℕ) (by unfold term; positivity)
  rw [hs.tsum_eq, moment, integral_undef h] at hp
  exact hp.false

end IntegralMethods.Beukers

#print axioms IntegralMethods.Beukers.moment_hasSum
#print axioms IntegralMethods.Beukers.integrable_kernel
