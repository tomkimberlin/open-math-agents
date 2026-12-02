import TwoCenters

/-! # The edge budget for two-vertex replacements in a square-free graph -/

open SimpleGraph Finset
namespace Erdos60TwoCenters

private theorem twice_edges {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    2 * G.edgeFinset.card = ∑ x : V, ∑ y : V, if G.Adj x y then 1 else 0 := by
  rw [G.two_mul_card_edgeFinset, Finset.card_filter, ← Finset.univ_product_univ, Finset.sum_product]

/-- Adding two nonadjacent centers contributes exactly the sum of the two neighborhood sizes. -/
theorem edges_attach {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A : Bool → Finset V) [DecidableRel (attach G (fun i => (A i : Set V))).Adj] :
    (attach G (fun i => (A i : Set V))).edgeFinset.card =
      G.edgeFinset.card + (A false).card + (A true).card := by
  classical
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
  rw [twice_edges, Nat.mul_add, Nat.mul_add, twice_edges]
  simp_rw [Fintype.sum_sum_type, Fintype.sum_bool, Finset.sum_add_distrib]
  simp only [attach, ↓reduceIte, Finset.mem_coe, zero_add, add_zero]
  simp only [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, Nat.cast_id]
  omega

/-- An extremal obstruction constrains the two attachment neighborhoods jointly,
including when neither new vertex alone has a profitable exchange. -/
theorem square_free_budget {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : (cycleGraph 4).Free G) (A : Bool → Finset V)
    (ht : ∀ i, Thin G (A i)) (hi : ((A false : Set V) ∩ (A true : Set V)).Subsingleton) :
    G.edgeFinset.card + (A false).card + (A true).card ≤
      extremalNumber (Fintype.card V + 2) (cycleGraph 4) := by
  classical
  have free := (attach_free_iff G (fun i => (A i : Set V))).2 ⟨hG,ht,hi⟩
  have bound := card_edgeFinset_le_extremalNumber free
  simpa [edges_attach, Nat.add_comm (Fintype.card V) 2] using bound

/-- If two individually square-free neighborhoods overlap in precisely two points
and the resulting graph is one edge above the extremal number, then the maximum
total size of a square-free pair of replacement neighborhoods is exactly one less.
The first clause bounds every simultaneous exchange; the second attains the bound. -/
theorem exact_exchange_bound {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : (cycleGraph 4).Free G) (A : Bool → Finset V)
    (ht : ∀ i, Thin G (A i)) [DecidableEq V]
    (hover : ((A false) ∩ (A true)).card = 2)
    (hex : G.edgeFinset.card + (A false).card + (A true).card =
      extremalNumber (Fintype.card V + 2) (cycleGraph 4) + 1) :
    (∀ B : Bool → Finset V, (∀ i, Thin G (B i)) →
      ((B false : Set V) ∩ (B true : Set V)).Subsingleton →
      (B false).card + (B true).card < (A false).card + (A true).card) ∧
    ∃ B : Bool → Finset V, (∀ i, Thin G (B i)) ∧
      ((B false : Set V) ∩ (B true : Set V)).Subsingleton ∧
      (B false).card + (B true).card + 1 = (A false).card + (A true).card := by
  constructor
  · intro B hB hi
    have hb := square_free_budget G hG B hB hi
    omega
  · obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < ((A false) ∩ (A true)).card by omega)
    let B : Bool → Finset V := fun i => if i then (A true).erase x else A false
    have hsub (i : Bool) : B i ⊆ A i := by
      cases i <;> simp [B, Finset.erase_subset]
    have heq : B false ∩ B true = (A false ∩ A true).erase x := by
      ext y
      simp [B, and_left_comm]
    have hcard : (B false ∩ B true).card ≤ 1 := by
      rw [heq, Finset.card_erase_of_mem hx, hover]
    refine ⟨B, ?_, ?_, ?_⟩
    · intro i z r hr s hs
      exact ht i z ⟨hsub i hr.1, hr.2⟩ ⟨hsub i hs.1, hs.2⟩
    · intro y hy z hz
      exact Finset.card_le_one.mp hcard y (Finset.mem_inter.mpr hy) z (Finset.mem_inter.mpr hz)
    · have hx' := (Finset.mem_inter.mp hx).2
      have hpos := Finset.card_pos.mpr ⟨x, hx'⟩
      simp only [B, Bool.false_eq_true, ↓reduceIte, Finset.card_erase_of_mem hx']
      omega

end Erdos60TwoCenters

#print axioms Erdos60TwoCenters.edges_attach
#print axioms Erdos60TwoCenters.square_free_budget

#print axioms Erdos60TwoCenters.exact_exchange_bound
