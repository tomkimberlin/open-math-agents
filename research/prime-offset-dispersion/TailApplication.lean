import OriginalTransfer
import TailSelection

/-! Selection of actual shifts from weighted comparison on every sufficiently distant tail. -/

namespace PrimeShiftAggregate
noncomputable section

/-- Every sufficiently large good prime supplies the genuine shift p−1. -/
theorem one_witness_of_good {p : ℕ} (hp : Good p) (h : 3 ≤ p) : 1 ∈ W (p-1) := by
  simp only [W,D,G,Finset.mem_filter,Finset.mem_Ico,Finset.mem_Ioc,offset_one]
  rw [Nat.sub_add_cancel (show 1 ≤ p by omega)]
  exact ⟨⟨⟨by omega,by omega⟩,by omega⟩,⟨by omega,by omega⟩,hp⟩

theorem tail_positive_of_unbounded (hug : ∀ b, ∃ p, b < p ∧ Good p)
    {N : ℕ} (w : ℕ → ℝ) (hw : ∀ n, N≤n → 0 < w n)
    (hs : Summable (fun i : ℕ => w (N+i) * ((W (N+i)).card : ℝ))) :
    0 < ∑' i : ℕ, w (N+i) * ((W (N+i)).card : ℝ) := by
  obtain ⟨p,hp,gp⟩ := hug (N+2)
  have h1 : N+(p-1-N)=p-1 := by omega
  have hpos := Finset.card_pos.mpr ⟨1,one_witness_of_good gp (by omega)⟩
  refine hs.tsum_pos ?_ (p-1-N) ?_
  · intro i
    exact mul_nonneg (hw _ (by omega)).le (Nat.cast_nonneg _)
  · rw [h1]
    exact mul_pos (hw _ (by omega)) (Nat.cast_pos.mpr hpos)

theorem h3at_of_no_future_good {b n : ℕ} (h : ∀ p, b<p → ¬ Good p) (hn : b≤n) : H3At n := by
  have he : G n = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨h₁,gp⟩ := Finset.mem_filter.mp hp
    exact h p (hn.trans_lt (Finset.mem_Ioc.mp h₁).1) gp
  simp [H3At,he]

/-- The remaining analytic input is a comparison of the two weighted tail
sums. This theorem handles both bounded and unbounded sets of good primes. -/
theorem arbitrarily_large_h3_of_tail_comparison {c : ℝ} (hc : c ≤ 16)
    (comparison : (∀ b, ∃ p, b<p ∧ Good p) → ∀ M : ℕ, ∃ N : ℕ, M<N ∧
      ∃ w : ℕ → ℝ, (∀ n, N≤n → 0<w n) ∧
        Summable (fun i : ℕ => w (N+i) * ((W (N+i)).card : ℝ)) ∧
        Summable (fun i : ℕ => w (N+i) * normalizedCount (N+i)) ∧
        (∑' i : ℕ, w (N+i) * normalizedCount (N+i)) ≤
          c * ∑' i : ℕ, w (N+i) * ((W (N+i)).card : ℝ)) :
    ∀ M, ∃ n, M < n ∧ H3At n := by
  intro M
  by_cases hug : ∀ b, ∃ p, b<p ∧ Good p
  · obtain ⟨N,hN,w,hw,hs,hs',hcomp⟩ := comparison hug M
    have pos := tail_positive_of_unbounded hug w hw hs
    obtain ⟨n,hn,_,hP⟩ := select_from_tail (by omega) c w hw hs hs' pos hcomp
    refine ⟨n,hN.trans_le hn,?_⟩
    unfold H3At
    have bound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg n))
      (Nat.cast_nonneg (α := ℝ) (W n).card)
    exact_mod_cast hP.trans bound
  · push Not at hug
    obtain ⟨b,hb⟩ := hug
    exact ⟨max b (M+1),by omega,h3at_of_no_future_good hb (le_max_left _ _)⟩

end
end PrimeShiftAggregate
