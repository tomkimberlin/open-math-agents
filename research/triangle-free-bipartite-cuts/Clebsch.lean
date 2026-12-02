import Petersen

/-!
The five coordinate cuts of the 5-regular Clebsch graph have pairwise
disjoint complements. The equivalent description via homomorphisms to the
projective cube PQ₄ is due to the cut-complement literature, including
DeVos and Šámal, "High-girth cubic graphs are homomorphic to the Clebsch
graph", https://arxiv.org/abs/math/0602580. The application to the Erdős 23
density split is recorded in the research note
https://erdosproblems.ai/wiki/research/triangle_free_bipartization/proof_sketch.
-/

namespace OMA.Erdos23Petersen

open Finset SimpleGraph
open scoped Classical
open OMA.R_Erdos23_erdos_23_R2 (same_mk)

abbrev ClebschVertex := {s : Finset (Fin 5) // Even s.card}

/-- The 5-regular Clebsch graph, on the even subsets of a five-element set,
with adjacency given by Hamming distance four. -/
def clebsch : SimpleGraph ClebschVertex where
  Adj a b := (univ.filter (fun i => ¬ (i ∈ a.val ↔ i ∈ b.val))).card = 4
  symm := ⟨fun a b h => by simpa only [iff_comm] using h⟩
  loopless := ⟨fun a h => by simp at h⟩

theorem clebsch_cut {V : Type} [Fintype V] (G : SimpleGraph V) (f : G →g clebsch) :
    ∃ S : Finset V, 25 * cost G S ≤ Fintype.card V ^ 2 := by
  let cuts : Fin 5 → Finset V := fun i => univ.filter fun v => i ∈ (f v).val
  apply palette_cut G cuts
  intro e he
  induction e using Sym2.ind with
  | h a b =>
    have hab : G.Adj a b := by simpa using he
    have hdiff : (univ.filter (fun i => ¬ (i ∈ (f a).val ↔ i ∈ (f b).val))).card = 4 :=
      f.map_adj hab
    have hpart := card_filter_add_card_filter_not (s := (univ : Finset (Fin 5)))
      (fun i => i ∈ (f a).val ↔ i ∈ (f b).val)
    have hsame : (univ.filter fun i => sameSide (cuts i) s(a,b)) =
        univ.filter (fun i => i ∈ (f a).val ↔ i ∈ (f b).val) := by
      apply filter_congr
      intro i _
      rw [sameSide, same_mk]
      simp [cuts]
    rw [hsame]
    simp only [card_univ, Fintype.card_fin] at hpart ⊢
    omega

/-- Every finite graph admitting a homomorphism to the 5-regular Clebsch
graph satisfies the Erdős bipartite-deletion bound. -/
theorem clebsch_deletion {V : Type} [Fintype V] (G : SimpleGraph V) (f : G →g clebsch) :
    ∃ H : SimpleGraph V, H ≤ G ∧ H.IsBipartite ∧
      25 * (G.edgeFinset \ H.edgeFinset).card ≤ Fintype.card V ^ 2 :=
  deletion_of_cut G (clebsch_cut G f)

end OMA.Erdos23Petersen

#print axioms OMA.Erdos23Petersen.clebsch_deletion
