import OMAReductions.R_Erdos23_erdos_23_R2

/-! Shared finite cut-counting lemmas. The neighborhood estimate is
the accepted R2 formalization of Erdős–Faudree–Pach–Spencer. -/

namespace OMA.Erdos23Petersen

open Finset SimpleGraph
open scoped Classical
open OMA.R_Erdos23_erdos_23_R2 (same_mk tri key)

abbrev sameSide {V : Type*} (S : Finset V) (e : Sym2 V) : Prop :=
  ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S)

noncomputable abbrev cost {V : Type*} [Fintype V] (G : SimpleGraph V) (S : Finset V) : ℕ :=
  (G.edgeFinset.filter (sameSide S)).card

theorem fractional_average {V ι : Type*} [Fintype V] [Fintype ι] [Nonempty ι]
    (G : SimpleGraph V) (cuts : ι → Finset V) (u v : ℕ)
    (cover : ∀ e ∈ G.edgeFinset,
      v * (univ.filter fun i => sameSide (cuts i) e).card ≤ u * Fintype.card ι) :
    ∃ i, v * cost G (cuts i) ≤ u * G.edgeFinset.card := by
  have htotal : (∑ i, v * cost G (cuts i)) ≤ Fintype.card ι * (u * G.edgeFinset.card) := by
    calc
      _ = ∑ e ∈ G.edgeFinset, v * (univ.filter (fun i => sameSide (cuts i) e)).card := by
        simp only [cost, card_filter, mul_sum]
        rw [sum_comm]
      _ ≤ ∑ _e ∈ G.edgeFinset, u * Fintype.card ι := sum_le_sum cover
      _ = _ := by simp [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
  by_contra! h
  have hlt := sum_lt_sum_of_nonempty (s := (univ : Finset ι)) univ_nonempty (fun i _ => h i)
  simp only [sum_const, card_univ, smul_eq_mul] at hlt
  omega

theorem neighborhood_bound {V : Type} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    (hG : G.CliqueFree 3) : ∃ S : Finset V,
      Fintype.card V ^ 2 * cost G S + 4 * G.edgeFinset.card ^ 2 ≤
        Fintype.card V ^ 2 * G.edgeFinset.card := by
  obtain ⟨v, hv⟩ := key G hG
  refine ⟨G.neighborFinset v, ?_⟩
  have hsub : G.edgeFinset.filter
        (fun e => ∀ x ∈ e, ∀ y ∈ e, (x ∈ G.neighborFinset v ↔ y ∈ G.neighborFinset v)) ⊆
      G.edgeFinset.filter (fun e => ∀ x ∈ e, x ∉ G.neighborFinset v) := by
    intro e he
    rw [mem_filter] at he ⊢
    obtain ⟨he1, he2⟩ := he
    refine ⟨he1, ?_⟩
    induction e using Sym2.ind with
    | h x y =>
      rw [same_mk] at he2
      rw [mem_edgeFinset, mem_edgeSet] at he1
      simp only [mem_neighborFinset] at he2 ⊢
      have hx : ¬ G.Adj v x := fun h => tri hG h (he2.1 h) he1
      have hy : ¬ G.Adj v y := fun h => tri hG (he2.2 h) h he1
      intro z hz
      rcases Sym2.mem_iff.1 hz with rfl | rfl
      · exact hx
      · exact hy
  simp only [cost, sameSide]
  have hcount := Nat.mul_le_mul_left (Fintype.card V ^ 2) (card_le_card hsub)
  omega

end OMA.Erdos23Petersen
