import Aggregate

namespace PrimeShiftAggregate
noncomputable section

def normalizedCount (n : ℕ) : ℝ := ((D n).card:ℝ)*(G n).card / n

/-- A non-strict bound on the total weighted masses forces a pointwise bound
at a shift of positive witness count. The tail is parametrized as N+i. -/
theorem select_from_tail {N : ℕ} (hN : 0 < N) (c : ℝ) (w : ℕ → ℝ)
    (hw : ∀ n, N≤n → 0 < w n)
    (hsW : Summable (fun i : ℕ => w (N+i) * ((W (N+i)).card : ℝ)))
    (hsP : Summable (fun i : ℕ => w (N+i) * normalizedCount (N+i)))
    (positive : 0 < ∑' i : ℕ, w (N+i) * ((W (N+i)).card : ℝ))
    (bound : (∑' i : ℕ, w (N+i) * normalizedCount (N+i)) ≤
      c * ∑' i : ℕ, w (N+i) * ((W (N+i)).card : ℝ)) :
    ∃ n, N ≤ n ∧ 0 < (W n).card ∧
      ((D n).card : ℝ) * (G n).card ≤ c * n * (W n).card := by
  have hex : ∃ i : ℕ, 0 < (W (N+i)).card := by
    by_contra! hz
    have eq (i : ℕ) : (W (N+i)).card = 0 := Nat.eq_zero_of_le_zero (hz i)
    simp [eq] at positive
  obtain ⟨i₀,hi₀⟩ := hex
  by_contra! fail
  have strict (i : ℕ) (hi : 0 < (W (N+i)).card) :
      c * (w (N+i) * (W (N+i)).card) < w (N+i) * normalizedCount (N+i) := by
    have hn : N ≤ N+i := by omega
    have hp : (0:ℝ) < (N+i:ℕ) := by exact_mod_cast (show 0<N+i by omega)
    have f := fail (N+i) hn hi
    have hratio : c*(W (N+i)).card < normalizedCount (N+i) := by
      apply (lt_div_iff₀ hp).mpr
      convert f using 1
      ring
    simpa only [mul_left_comm c (w (N+i))] using mul_lt_mul_of_pos_left hratio (hw _ hn)
  have all (i : ℕ) :
      c * (w (N+i) * (W (N+i)).card) ≤ w (N+i) * normalizedCount (N+i) := by
    by_cases hp : 0 < (W (N+i)).card
    · exact (strict i hp).le
    have hz : (W (N+i)).card=0 := by omega
    have wn := (hw (N+i) (by omega)).le
    simp only [hz,Nat.cast_zero,mul_zero]
    exact mul_nonneg wn (by unfold normalizedCount; positivity)
  have hlt := (hsW.mul_left c).tsum_lt_tsum all (strict i₀ hi₀) hsP
  rw [tsum_mul_left] at hlt
  exact hlt.not_ge bound

end
end PrimeShiftAggregate
