import EndpointWeights
import TailApplication

/-! Finite endpoint comparisons give an inequality of infinite tail sums.
Every prime contributing on a bounded range of shifts is captured before
five times the top shift. This permits a finite exhaustion without interchanging
conditionally convergent series. -/

namespace PrimeShiftAggregate.Endpoint
noncomputable section
open Filter
open scoped BigOperators

private theorem sum_shift (f : ℕ → ℝ) (N L : ℕ) :
    ∑ n ∈ Finset.Icc N L, f n = ∑ i ∈ Finset.range (L+1-N), f (N+i) := by
  refine Finset.sum_bij' (fun n _ => n-N) (fun i _ => N+i) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    obtain ⟨h₁,h₂⟩ := Finset.mem_Icc.mp hn
    exact Finset.mem_range.mpr (by omega)
  · intro i hi
    have h := Finset.mem_range.mp hi
    exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  · intro n hn
    have h := (Finset.mem_Icc.mp hn).1
    omega
  · intro i _
    omega
  · intro n hn
    have h := (Finset.mem_Icc.mp hn).1
    rw [show N+(n-N) = n by omega]

/-- Comparison on every sufficiently large endpoint gives comparison on the
whole shift tail. The left-hand series is summable as a consequence. -/
theorem tsum_comparison {N : ℕ} (v w : ℕ → ℝ) {c : ℝ} (hc : 0≤c)
    (hv : ∀ n, N≤n → 0≤v n) (hw : ∀ n, N≤n → 0≤w n)
    (hs : Summable (fun i : ℕ => w (N+i) * ((W (N+i)).card : ℝ)))
    (hr : ∀ p, N<p → Good p → 5*F (4*p/5)<p)
    (he : ∀ p, N<p → Good p → (∑ u ∈ Finset.Icc 1 (cutoff N p), v (p-u)) ≤
      c * ∑ t ∈ offsetIndices (cutoff N p), w (p-offset t)) :
    Summable (fun i : ℕ => v (N+i)*((G (N+i)).card : ℝ)) ∧
      (∑' i : ℕ, v (N+i)*((G (N+i)).card : ℝ)) ≤
      c * ∑' i : ℕ, w (N+i)*((W (N+i)).card : ℝ) := by
  have pos (i : ℕ) : 0≤v (N+i)*((G (N+i)).card : ℝ) :=
    mul_nonneg (hv _ (by omega)) (Nat.cast_nonneg _)
  have bound (K : ℕ) : (∑ i ∈ Finset.range K, v (N+i)*((G (N+i)).card : ℝ)) ≤
      c * ∑' i : ℕ, w (N+i)*((W (N+i)).card : ℝ) := by
    let L := 5*(N+K)
    let P := (Finset.Ioc N L).filter Good
    have hp {p : ℕ} (h : p∈P) : N<p ∧ p≤L ∧ Good p := by
      obtain ⟨hi,hg⟩ := Finset.mem_filter.mp h
      exact ⟨(Finset.mem_Ioc.mp hi).1,(Finset.mem_Ioc.mp hi).2,hg⟩
    have hfin := finite_comparison (N := N) (L := L) P v w c
      (fun _ h => (hp h).2.1) (fun _ h => (hp h).2.2)
      (fun _ h => hr _ (hp h).1 (hp h).2.2) (fun _ h => he _ (hp h).1 (hp h).2.2)
    rw [sum_shift,sum_shift] at hfin
    have hmatch (i : ℕ) (hi : i∈Finset.range K) : G (N+i) ∩ P = G (N+i) := by
      apply Finset.inter_eq_left.mpr
      intro p hg
      obtain ⟨hin,hgood⟩ := Finset.mem_filter.mp hg
      obtain ⟨hnp,hpn⟩ := Finset.mem_Ioc.mp hin
      have h := Finset.mem_range.mp hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega,by dsimp [L]; omega⟩,hgood⟩
    calc
      _ = ∑ i ∈ Finset.range K, v (N+i)*((G (N+i) ∩ P).card : ℝ) := by
        exact Finset.sum_congr rfl fun i hi => by rw [hmatch i hi]
      _ ≤ ∑ i ∈ Finset.range (L+1-N), v (N+i)*((G (N+i) ∩ P).card : ℝ) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · exact Finset.range_mono (by dsimp [L]; omega)
        · exact fun i _ _ => mul_nonneg (hv _ (by omega)) (Nat.cast_nonneg _)
      _ ≤ _ := hfin
      _ ≤ c * ∑ i ∈ Finset.range (L+1-N), w (N+i)*((W (N+i)).card : ℝ) := by
        apply mul_le_mul_of_nonneg_left _ hc
        apply Finset.sum_le_sum
        intro i _
        exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Finset.card_filter_le _ _)) (hw _ (by omega))
      _ ≤ _ := mul_le_mul_of_nonneg_left (hs.sum_le_tsum _ (fun i _ =>
        mul_nonneg (hw _ (by omega)) (Nat.cast_nonneg _))) hc
  exact ⟨summable_of_sum_range_le pos bound,Real.tsum_le_of_sum_range_le pos bound⟩

def cubeWeight (n : ℕ) : ℝ := 1/(n : ℝ)^3

/-- The witness mass converges on every tail by comparison with the square
reciprocal series. -/
theorem summable_cube_witness (N : ℕ) :
    Summable (fun i : ℕ => cubeWeight (N+i)*((W (N+i)).card : ℝ)) := by
  have hs := (Real.summable_one_div_nat_pow (p := 2)).mpr (by decide)
  refine Summable.of_nonneg_of_le (fun i => by unfold cubeWeight; positivity) ?_
    (hs.comp_injective (show Function.Injective (fun i : ℕ => N+i) from fun _ _ h => Nat.add_left_cancel h))
  intro i
  have h : (W (N+i)).card ≤ N+i := by
    have hi : W (N+i) ⊆ Finset.Ico 1 (N+i) :=
      (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
    have h' := Finset.card_le_card hi
    simpa using h'.trans (show (Finset.Ico 1 (N+i)).card ≤ N+i by simp)
  have h' : ((W (N+i)).card : ℝ) ≤ (N+i : ℕ) := by exact_mod_cast h
  change (1/((N+i : ℕ) : ℝ)^3) * ((W (N+i)).card : ℝ) ≤ 1/((N+i : ℕ) : ℝ)^2
  by_cases hz : N+i=0
  · simp [hz]
  · have hn : (0 : ℝ) < (N+i : ℕ) := by exact_mod_cast (Nat.pos_of_ne_zero hz)
    calc
      _ ≤ (1/((N+i : ℕ) : ℝ)^3) * (N+i : ℕ) :=
        mul_le_mul_of_nonneg_left h' (by positivity)
      _ = _ := by field_simp

/-- Dominance is stated solely as an explicit finite inequality for one
endpoint. The two kernels are evaluated at the actual shift. -/
def dominates (N p : ℕ) (c : ℝ) : Prop :=
  (∑ u ∈ Finset.Icc 1 (cutoff N p),
    cubeWeight (p-u) * ((D (p-u)).card : ℝ) / ((p-u : ℕ) : ℝ)) ≤
  c * ∑ t ∈ offsetIndices (cutoff N p), cubeWeight (p-offset t)

theorem normalized_tail {c : ℝ} (hc : 0≤c) {N : ℕ}
    (hr : ∀ p, N<p → Good p → 5*F (4*p/5)<p)
    (he : ∀ p, N<p → Good p → dominates N p c) :
    Summable (fun i : ℕ => cubeWeight (N+i)*normalizedCount (N+i)) ∧
      (∑' i : ℕ, cubeWeight (N+i)*normalizedCount (N+i)) ≤
      c * ∑' i : ℕ, cubeWeight (N+i)*((W (N+i)).card : ℝ) := by
  have h := tsum_comparison (N := N) (fun n => cubeWeight n * (D n).card / n) cubeWeight hc
    (by intro _ _; unfold cubeWeight; positivity) (by intro _ _; unfold cubeWeight; positivity)
    (summable_cube_witness N) hr he
  have eq (i : ℕ) : cubeWeight (N+i) * ((D (N+i)).card : ℝ) / (N+i : ℕ) * (G (N+i)).card =
      cubeWeight (N+i)*normalizedCount (N+i) := by unfold normalizedCount; ring
  simp_rw [eq] at h
  exact h

end
end PrimeShiftAggregate.Endpoint
