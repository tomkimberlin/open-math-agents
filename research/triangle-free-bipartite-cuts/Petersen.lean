import CutEstimates

/-!
For a finite graph, a nonempty family of cuts crossing each edge in at
least four fifths of its members suffices for the Erdős bipartite deletion
bound. This applies to every graph with a (5k,2k)-multicoloring, including all
graphs admitting a homomorphism into the Petersen graph KG(5,2).

The dense case uses the Erdős–Faudree–Pach–Spencer neighborhood estimate
already verified in Left to Solve's reduction R2 for Erdős problem 23.
The Clebsch and Petersen homomorphism argument is recorded in the research note
https://erdosproblems.ai/wiki/research/triangle_free_bipartization/proof_sketch.
-/

namespace OMA.Erdos23Petersen

open SimpleGraph Finset
open scoped Classical
open OMA.R_Erdos23_erdos_23_R2 (same_mk cut_graph)

/-- Double counting the pairs consisting of a cut and an edge it misses. -/
theorem palette_average {V ι : Type*} [Fintype V] [Fintype ι] [Nonempty ι]
    (G : SimpleGraph V) (cuts : ι → Finset V)
    (cover : ∀ e ∈ G.edgeFinset,
      5 * (univ.filter fun i => sameSide (cuts i) e).card ≤ Fintype.card ι) :
    ∃ i, 5 * cost G (cuts i) ≤ G.edgeFinset.card := by
  simpa using fractional_average G cuts 1 5 (by simpa using cover)

/-- At order N the dense bound applies as soon as the edge count reaches N²/5. -/
theorem dense_all_orders {V : Type} [Fintype V] [Nonempty V] (K : SimpleGraph V)
    (hK : K.CliqueFree 3) (hd : Fintype.card V ^ 2 ≤ 5 * K.edgeFinset.card) :
    ∃ S : Finset V, 25 * cost K S ≤ Fintype.card V ^ 2 := by
  obtain ⟨S, hv⟩ := neighborhood_bound K hK
  refine ⟨S, ?_⟩
  set F := cost K S
  set E := K.edgeFinset.card
  set N := Fintype.card V
  have hv' : (N : ℤ)^2 * F + 4*(E : ℤ)^2 ≤ (N : ℤ)^2 * E := by exact_mod_cast hv
  have hd' : (N : ℤ)^2 ≤ 5*(E : ℤ) := by exact_mod_cast hd
  have hN : 0 < N := Fintype.card_pos
  have hN' : (0 : ℤ) < N := by exact_mod_cast hN
  have hmult : (N : ℤ)^2 * (25 * F) ≤ (N : ℤ)^2 * (N : ℤ)^2 := by
    nlinarith only [hv', mul_nonneg (sub_nonneg.mpr hd')
      (show 0 ≤ 20*(E : ℤ) - (N : ℤ)^2 by linarith [sq_nonneg (N : ℤ)])]
  exact_mod_cast (le_of_mul_le_mul_left hmult (sq_pos_of_pos hN'))

/-- Every cut misses some edge of a triangle. If all edge miss frequencies
are at most 1/5, their three frequencies cannot cover the whole family. -/
theorem palette_triangle_free {V : Type} {ι : Type*} [Fintype V] [Fintype ι] [Nonempty ι]
    (G : SimpleGraph V) (cuts : ι → Finset V)
    (cover : ∀ e ∈ G.edgeFinset,
      5 * (univ.filter fun i => sameSide (cuts i) e).card ≤ Fintype.card ι) :
    G.CliqueFree 3 := by
  intro t ht
  obtain ⟨a,b,c,hab,hac,hbc,-⟩ := is3Clique_iff.mp ht
  let missed (u v : V) : Finset ι := univ.filter fun i => sameSide (cuts i) s(u,v)
  have bound (u v : V) (h : G.Adj u v) : 5 * (missed u v).card ≤ Fintype.card ι :=
    cover s(u,v) (by simpa using h)
  have covered : univ ⊆ (missed a b ∪ missed a c) ∪ missed b c := by
    intro i _
    simp only [missed, mem_union, mem_filter, mem_univ, true_and]
    rw [sameSide, same_mk, sameSide, same_mk, sameSide, same_mk]
    tauto
  have total := card_le_card covered
  rw [card_univ] at total
  have h1 := card_union_le (missed a b ∪ missed a c) (missed b c)
  have h2 := card_union_le (missed a b) (missed a c)
  have hpos : 0 < Fintype.card ι := Fintype.card_pos
  have h3 := bound a b hab
  have h4 := bound a c hac
  have h5 := bound b c hbc
  omega

theorem palette_cut {V : Type} {ι : Type*} [Fintype V] [Fintype ι] [Nonempty ι]
    (G : SimpleGraph V) (cuts : ι → Finset V)
    (cover : ∀ e ∈ G.edgeFinset,
      5 * (univ.filter fun i => sameSide (cuts i) e).card ≤ Fintype.card ι) :
    ∃ S : Finset V, 25 * cost G S ≤ Fintype.card V ^ 2 := by
  obtain ⟨i, hi⟩ := palette_average G cuts cover
  by_cases hd : 5 * G.edgeFinset.card ≤ Fintype.card V ^ 2
  · exact ⟨cuts i, by omega⟩
  cases isEmpty_or_nonempty V with
  | inl h =>
    have he : G.edgeFinset = ∅ := by
      apply eq_empty_of_forall_notMem
      intro e
      induction e using Sym2.ind with
      | h x y => exact isEmptyElim x
    simp [he] at hd
  | inr h => exact dense_all_orders G (palette_triangle_free G cuts cover) (by omega)

theorem deletion_of_cut {V : Type} [Fintype V] (G : SimpleGraph V)
    (h : ∃ S : Finset V, 25 * cost G S ≤ Fintype.card V ^ 2) :
    ∃ H : SimpleGraph V, H ≤ G ∧ H.IsBipartite ∧
      25 * (G.edgeFinset \ H.edgeFinset).card ≤ Fintype.card V ^ 2 := by
  obtain ⟨S, hS⟩ := h
  obtain ⟨H, hHG, hb, hcount⟩ := cut_graph G S
  refine ⟨H, hHG, hb, ?_⟩
  rw [hcount]
  simpa only [cost, sameSide] using hS

/-- The same certificate supplies the actual bipartite subgraph and counts
exactly the omitted unordered edges, as in the Formal Conjectures target. -/
theorem palette_deletion {V : Type} {ι : Type*} [Fintype V] [Fintype ι] [Nonempty ι]
    (G : SimpleGraph V) (cuts : ι → Finset V)
    (cover : ∀ e ∈ G.edgeFinset,
      5 * (univ.filter fun i => sameSide (cuts i) e).card ≤ Fintype.card ι) :
    ∃ H : SimpleGraph V, H ≤ G ∧ H.IsBipartite ∧
      25 * (G.edgeFinset \ H.edgeFinset).card ≤ Fintype.card V ^ 2 :=
  deletion_of_cut G (palette_cut G cuts cover)

/-- A finite fractional coloring with q symbols, b symbols per vertex,
and q/b ≤ 5/2 supplies the desired vertex cut. -/
theorem fractional_cut {V : Type} {ι : Type*} [Fintype V] [Fintype ι] [Nonempty ι]
    (G : SimpleGraph V) (b : ℕ) (ratio : 2 * Fintype.card ι ≤ 5*b)
    (f : V → Finset ι) (width : ∀ v, (f v).card = b)
    (sep : ∀ ⦃u v⦄, G.Adj u v → Disjoint (f u) (f v)) :
    ∃ S : Finset V, 25 * cost G S ≤ Fintype.card V ^ 2 := by
  let cuts : ι → Finset V := fun i => univ.filter fun v => i ∈ f v
  apply palette_cut G cuts
  intro e he
  induction e using Sym2.ind with
  | h a b =>
    have hab : G.Adj a b := by simpa using he
    have hmiss : (univ.filter fun i => sameSide (cuts i) s(a,b)) =
        univ \ (f a ∪ f b) := by
      ext i
      rw [mem_filter, sameSide, same_mk]
      simp only [cuts, mem_filter, mem_univ, true_and, mem_sdiff, mem_union]
      have h : i ∈ f a → i ∉ f b := fun hi => Finset.disjoint_left.mp (sep hab) hi
      tauto
    rw [hmiss, card_sdiff_of_subset (subset_univ _), card_univ,
      card_union_of_disjoint (sep hab), width, width]
    omega

theorem fractional_deletion {V : Type} {ι : Type*} [Fintype V] [Fintype ι] [Nonempty ι]
    (G : SimpleGraph V) (b : ℕ) (ratio : 2 * Fintype.card ι ≤ 5*b)
    (f : V → Finset ι) (width : ∀ v, (f v).card = b)
    (sep : ∀ ⦃u v⦄, G.Adj u v → Disjoint (f u) (f v)) :
    ∃ H : SimpleGraph V, H ≤ G ∧ H.IsBipartite ∧
      25 * (G.edgeFinset \ H.edgeFinset).card ≤ Fintype.card V ^ 2 :=
  deletion_of_cut G (fractional_cut G b ratio f width sep)

/-- The exact ratio 5/2, written as a (5k,2k)-multicoloring. -/
theorem multicoloring_deletion {V : Type} {ι : Type*} [Fintype V] [Fintype ι]
    (G : SimpleGraph V) (k : ℕ) (hk : 0 < k) (total : Fintype.card ι = 5*k)
    (f : V → Finset ι) (width : ∀ v, (f v).card = 2*k)
    (sep : ∀ ⦃u v⦄, G.Adj u v → Disjoint (f u) (f v)) :
    ∃ H : SimpleGraph V, H ≤ G ∧ H.IsBipartite ∧
      25 * (G.edgeFinset \ H.edgeFinset).card ≤ Fintype.card V ^ 2 := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  exact fractional_deletion G (2*k) (by omega) f width sep

abbrev PetersenVertex := {s : Finset (Fin 5) // s.card = 2}

/-- The Petersen graph in its Kneser representation KG(5,2). -/
def petersen : SimpleGraph PetersenVertex where
  Adj a b := Disjoint a.val b.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun a h => by
    obtain ⟨i, hi⟩ := card_pos.mp (by rw [a.property]; decide : 0 < a.val.card)
    exact disjoint_left.mp h hi hi⟩

/-- Covers all finite subgraphs of blow-ups of the Petersen graph, using the
projection to the ten Kneser vertices. -/
theorem petersen_deletion {V : Type} [Fintype V] (G : SimpleGraph V) (f : G →g petersen) :
    ∃ H : SimpleGraph V, H ≤ G ∧ H.IsBipartite ∧
      25 * (G.edgeFinset \ H.edgeFinset).card ≤ Fintype.card V ^ 2 := by
  apply multicoloring_deletion G 1 (by decide) (ι := Fin 5) (by decide)
    (fun v => (f v).val) (fun v => (f v).property)
  exact fun _ _ h => f.map_adj h

/-- The restricted R1.H1 conclusion. No assumptions on density or maximality
are necessary when the graph maps to KG(5,2). -/
theorem petersen_H1 {V : Type} [Fintype V] (n : ℕ) (hn : Fintype.card V = 5*n)
    (G : SimpleGraph V) (f : G →g petersen) :
    ∃ S : Finset V,
      (G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S))).card ≤ n^2 := by
  obtain ⟨S, hS⟩ := fractional_cut G 2 (ι := Fin 5) (by decide)
    (fun v => (f v).val) (fun v => (f v).property) (fun _ _ h => f.map_adj h)
  rw [hn, mul_pow] at hS
  refine ⟨S, ?_⟩
  simpa only [cost, sameSide] using (show cost G S ≤ n^2 by omega)

end OMA.Erdos23Petersen

#print axioms OMA.Erdos23Petersen.palette_triangle_free
#print axioms OMA.Erdos23Petersen.palette_cut
#print axioms OMA.Erdos23Petersen.fractional_cut
#print axioms OMA.Erdos23Petersen.petersen_H1
#print axioms OMA.Erdos23Petersen.multicoloring_deletion
#print axioms OMA.Erdos23Petersen.petersen_deletion
