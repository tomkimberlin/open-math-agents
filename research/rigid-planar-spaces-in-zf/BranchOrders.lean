import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.SetTheory.Cardinal.Finite

/-!
A finite branch order is the cardinality of the set of components of the
punctured space. The lemmas record the rigidity and nonhomeomorphism tests
used for closed planar subtrees. Nat.card assigns zero to infinite types.
-/

namespace MO107785.BranchOrders

open Set

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

noncomputable def order (x : X) : ℕ := Nat.card (ConnectedComponents {z : X // z ≠ x})

theorem order_map (h : X ≃ₜ Y) (x : X) : order (h x) = order x := by
  let e : {z : X // z ≠ x} ≃ₜ {z : Y // z ≠ h x} :=
    h.subtype (fun z => h.injective.ne_iff.symm)
  have hc (y) : IsConnected (e ⁻¹' {y}) := by
    have he : e ⁻¹' {y} = {e.symm y} := by
      ext z
      exact e.toEquiv.eq_symm_apply.symm
    rw [he]
    exact isConnected_singleton
  exact Nat.card_congr (e.isQuotientMap.isCoinducing.connectedComponentsHomeomorph hc).toEquiv.symm

/-- A finite nonzero order represented only once singles out the point
topologically. Density of such points forces every homeomorphism to be the identity. -/
theorem rigid_of_dense_unique_order [T2Space X]
    (hd : Dense {x : X | 3 ≤ order x ∧ ∀ y, order y = order x → y = x})
    (h : X ≃ₜ X) : ∀ x, h x = x := by
  have hh : {x : X | 3 ≤ order x ∧ ∀ y, order y = order x → y = x} ⊆
      {x : X | h x = id x} := fun x hx => hx.2 (h x) (order_map h x)
  have hclosed := closure_minimal hh (isClosed_eq h.continuous continuous_id)
  rw [hd.closure_eq] at hclosed
  exact fun x => hclosed (mem_univ x)

/-- An order realized on exactly one side prevents a homeomorphism. -/
theorem not_homeomorphic_of_order (y : Y) (hn : ∀ x : X, order x ≠ order y) :
    ¬ Nonempty (X ≃ₜ Y) := by
  rintro ⟨h⟩
  obtain ⟨x,rfl⟩ := h.surjective y
  exact hn x (order_map h x).symm

end MO107785.BranchOrders

#print axioms MO107785.BranchOrders.order_map
#print axioms MO107785.BranchOrders.rigid_of_dense_unique_order
#print axioms MO107785.BranchOrders.not_homeomorphic_of_order
