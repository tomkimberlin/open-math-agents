import EndpointDominance
import EndpointTail
import TailApplication

/-! The prime number theorem yields the dispersion inequality for arbitrarily large
actual shifts. If the good primes are unbounded, the selected shifts have witnesses
and admit every fixed real factor strictly greater than four. -/
namespace PrimeShiftAggregate
noncomputable section
open Filter
open scoped Topology
open Endpoint

/-- Reordering the weighted counts is valid on every sufficiently far tail. -/
theorem normalized_tail_of_PNT (pnt : PrimeNumberTheoremInput) {c : ℝ} (hc : 4<c) :
    ∀ᶠ N : ℕ in atTop,
      Summable (fun i : ℕ => cubeWeight (N+i)*normalizedCount (N+i)) ∧
      (∑' i : ℕ, cubeWeight (N+i)*normalizedCount (N+i)) ≤
        c * ∑' i : ℕ, cubeWeight (N+i)*((W (N+i)).card : ℝ) := by
  obtain ⟨K, hK⟩ := eventually_atTop.mp ((eventually_dominance pnt hc).and eventually_rank)
  filter_upwards [eventually_ge_atTop K] with N hN
  exact normalized_tail (by linarith)
    (fun p h _ => (hK p (hN.trans h.le)).2)
    (fun p h _ => (hK p (hN.trans h.le)).1 N h)

private theorem cubeWeight_pos_on_tail {N n : ℕ} (hN : 0<N) (hn : N≤n) : 0 < cubeWeight n := by
  have h : 0 < (n : ℝ) := by exact_mod_cast hN.trans_le hn
  unfold cubeWeight
  positivity

/-- Every real factor above four is attained at arbitrarily large shifts of positive
witness count, provided the set of good primes is unbounded. -/
theorem arbitrarily_large_positive_dispersion_of_PNT (pnt : PrimeNumberTheoremInput)
    (unbounded : ∀ b : ℕ, ∃ p, b<p ∧ Good p) {c : ℝ} (hc : 4<c) :
    ∀ M : ℕ, ∃ n, M<n ∧ 0<(W n).card ∧
      ((D n).card : ℝ)*(G n).card ≤ c*n*(W n).card := by
  obtain ⟨K,hK⟩ := eventually_atTop.mp (normalized_tail_of_PNT pnt hc)
  intro M
  let N := max K (M+1)
  have hN : M<N := (show M<M+1 by omega).trans_le (le_max_right _ _)
  have h₀ : 0<N := by omega
  obtain ⟨hs, bound⟩ := hK N (le_max_left _ _)
  have hw (n : ℕ) (hn : N≤n) := cubeWeight_pos_on_tail h₀ hn
  have hW := summable_cube_witness N
  have pos := tail_positive_of_unbounded unbounded cubeWeight hw hW
  obtain ⟨n, hn, witness, comparison⟩ := select_from_tail h₀ c cubeWeight hw hW hs pos bound
  exact ⟨n,hN.trans_le hn,witness,comparison⟩

/-- The actual factor-sixteen target holds on arbitrarily large shifts, whether the good
primes are bounded or unbounded. In the bounded case the prime window is eventually empty. -/
theorem arbitrarily_large_H3At_of_PNT (pnt : PrimeNumberTheoremInput) :
    ∀ M : ℕ, ∃ n, M<n ∧ H3At n := by
  apply arbitrarily_large_h3_of_tail_comparison (c := 16) le_rfl
  intro _ M
  obtain ⟨K,hK⟩ := eventually_atTop.mp (normalized_tail_of_PNT pnt (c := 16) (by norm_num))
  let N := max K (M+1)
  have hN : M<N := (show M<M+1 by omega).trans_le (le_max_right _ _)
  have h₀ : 0<N := by omega
  obtain ⟨hs,bound⟩ := hK N (le_max_left _ _)
  exact ⟨N,hN,cubeWeight,fun _ hn => cubeWeight_pos_on_tail h₀ hn,
    summable_cube_witness N,hs,bound⟩

#print axioms normalized_tail_of_PNT
#print axioms arbitrarily_large_positive_dispersion_of_PNT
#print axioms arbitrarily_large_H3At_of_PNT

end
end PrimeShiftAggregate
