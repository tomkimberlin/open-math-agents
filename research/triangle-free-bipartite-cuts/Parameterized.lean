import CutEstimates

/-! A quantitative bound from the fractional cut covering parameter and the
Erdős–Faudree–Pach–Spencer neighborhood estimate. -/

namespace OMA.Erdos23Petersen

open Finset SimpleGraph
open scoped Classical

private theorem optimize_cost (D E N u v : ℤ) (hN : 0 < N) (hu : 0 ≤ u)
    (huv : 2*u ≤ v) (h1 : v*D ≤ u*E) (h2 : N^2 * D + 4*E^2 ≤ N^2 * E) :
    4*v^2*D ≤ u*(v-u)*N^2 := by
  by_cases hs : 4*v*E ≤ (v-u)*N^2
  · nlinarith only [mul_nonneg (show 0 ≤ 4*v by omega) (sub_nonneg.mpr h1),
      mul_nonneg hu (sub_nonneg.mpr hs)]
  · have hleft : 0 ≤ 4*v*E - (v-u)*N^2 := by linarith
    have hright : 0 ≤ 4*v*E - u*N^2 := by
      nlinarith only [hleft, mul_nonneg (show 0 ≤ v-2*u by omega) (sq_nonneg N)]
    have hmult : N^2 * (4*v^2*D) ≤ N^2 * (u*(v-u)*N^2) := by
      nlinarith only [mul_nonneg hleft hright,
        mul_nonneg (show 0 ≤ 4*v^2 by positivity) (sub_nonneg.mpr h2)]
    exact le_of_mul_le_mul_left hmult (sq_pos_of_pos hN)

/-- If every edge of a triangle-free graph is missed in at most a fraction
q ≤ 1/2 of a finite family of cuts, some cut misses at most q(1−q)N²/4 edges.
The statement uses q=u/v and clears denominators. -/
theorem parameterized_cut {V : Type} {ι : Type*} [Fintype V] [Fintype ι] [Nonempty ι]
    (G : SimpleGraph V) (hG : G.CliqueFree 3) (cuts : ι → Finset V) (u v : ℕ)
    (ratio : 2*u ≤ v) (cover : ∀ e ∈ G.edgeFinset,
      v * (univ.filter fun i => sameSide (cuts i) e).card ≤ u * Fintype.card ι) :
    ∃ S : Finset V, 4*v^2 * cost G S ≤ u*(v-u) * Fintype.card V^2 := by
  cases isEmpty_or_nonempty V with
  | inl h =>
    have he : G.edgeFinset = ∅ := by
      apply eq_empty_of_forall_notMem
      intro e
      induction e using Sym2.ind with
      | h x y => exact isEmptyElim x
    exact ⟨∅, by simp [cost, he]⟩
  | inr h =>
    obtain ⟨S, -, least⟩ := exists_min_image (univ : Finset (Finset V)) (cost G) univ_nonempty
    obtain ⟨i, hpalette⟩ := fractional_average G cuts u v cover
    obtain ⟨T, hneigh⟩ := neighborhood_bound G hG
    have h1 := (Nat.mul_le_mul_left v (least (cuts i) (mem_univ _))).trans hpalette
    have h2 := (Nat.add_le_add_right
      (Nat.mul_le_mul_left (Fintype.card V ^ 2) (least T (mem_univ _))) _).trans hneigh
    have hN : 0 < Fintype.card V := Fintype.card_pos
    have hint := optimize_cost (cost G S) G.edgeFinset.card (Fintype.card V) u v
      (by exact_mod_cast hN) (by positivity) (by exact_mod_cast ratio)
      (by exact_mod_cast h1) (by exact_mod_cast h2)
    refine ⟨S, ?_⟩
    have huv : u ≤ v := by omega
    zify [huv]
    exact hint

end OMA.Erdos23Petersen

#print axioms OMA.Erdos23Petersen.parameterized_cut
