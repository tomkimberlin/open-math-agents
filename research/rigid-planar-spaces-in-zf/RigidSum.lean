import Mathlib

/-! Rigidity of the one-point compactification of a sum of pairwise
nonhomeomorphic nontrivial compact connected rigid spaces. -/

open Set Topology
open scoped OnePoint

namespace OMA.RigidTags

variable {ι : Type*} (K : ι → Type*) [∀ i, TopologicalSpace (K i)]
abbrev X := OnePoint (Σ i, K i)

def incl (i : ι) (x : K i) : X K := ((⟨i,x⟩ : Σ i, K i) : X K)

theorem embedding (i : ι) : IsOpenEmbedding (incl K i) :=
  OnePoint.isOpenEmbedding_coe.comp IsOpenEmbedding.sigmaMk

theorem clopen [∀ i, CompactSpace (K i)] (i : ι) : IsClopen (range (incl K i)) := by
  change IsClopen (range (((↑) : (Σ i, K i) → X K) ∘ Sigma.mk i))
  rw [range_comp]
  exact ⟨OnePoint.isClosed_image_coe.mpr ⟨isClosed_range_sigmaMk,
    isCompact_range continuous_sigmaMk⟩,OnePoint.isOpen_image_coe.mpr isOpen_range_sigmaMk⟩

theorem component_pt [∀ i, CompactSpace (K i)] [∀ i, ConnectedSpace (K i)]
    (i : ι) (x : K i) : connectedComponent (incl K i x) = range (incl K i) :=
  ((clopen K i).connectedComponent_subset (mem_range_self x)).antisymm
    ((isConnected_range (embedding K i).continuous).subset_connectedComponent (mem_range_self x))

theorem component_infty [∀ i, CompactSpace (K i)] :
    connectedComponent (∞ : X K) = {∞} := by
  apply Subset.antisymm _ (singleton_subset_iff.mpr mem_connectedComponent)
  intro z hz
  induction z using OnePoint.rec with
  | infty => rfl
  | coe z =>
    obtain ⟨i,x⟩ := z
    have h : (∞ : X K) ∈ (range (incl K i))ᶜ := by
      rintro ⟨x,h⟩
      exact OnePoint.coe_ne_infty _ h
    exact False.elim (((clopen K i).compl.connectedComponent_subset h hz) (mem_range_self x))

theorem component_image {Y : Type*} [TopologicalSpace Y] (h : Y ≃ₜ Y) (x : Y) :
    h '' connectedComponent x = connectedComponent (h x) := by
  simpa [connectedComponentIn_univ] using h.image_connectedComponentIn (s := univ) (x := x) (mem_univ x)

variable [∀ i, CompactSpace (K i)] [∀ i, ConnectedSpace (K i)] [∀ i, Nontrivial (K i)]

theorem ne_infty_image (h : X K ≃ₜ X K) (i : ι) (x : K i) : h (incl K i x) ≠ ∞ := by
  intro he
  have hc := component_image h (incl K i x)
  rw [component_pt,he,component_infty] at hc
  obtain ⟨y,hy⟩ := exists_ne x
  have hm : h (incl K i y) ∈ ({∞} : Set (X K)) := hc ▸ mem_image_of_mem _ (mem_range_self y)
  exact hy ((embedding K i).injective (h.injective ((mem_singleton_iff.mp hm).trans he.symm)))

noncomputable def induced (h : X K ≃ₜ X K) {i j : ι}
    (he : h '' range (incl K i) = range (incl K j)) : K i ≃ₜ K j :=
  (embedding K i).isEmbedding.toHomeomorph |>.trans
    ((h.isEmbedding.homeomorphImage _).trans
      ((Homeomorph.setCongr he).trans (embedding K j).isEmbedding.toHomeomorph.symm))

omit [∀ i, CompactSpace (K i)] [∀ i, ConnectedSpace (K i)] [∀ i, Nontrivial (K i)] in
theorem induced_apply (h : X K ≃ₜ X K) {i j : ι}
    (he : h '' range (incl K i) = range (incl K j)) (x : K i) :
    incl K j (induced K h he x) = h (incl K i x) := by
  let e := (embedding K j).isEmbedding.toHomeomorph
  have hh := e.apply_symm_apply ((Homeomorph.setCongr he)
    ((h.isEmbedding.homeomorphImage _) ((embedding K i).isEmbedding.toHomeomorph x)))
  exact congrArg Subtype.val hh

theorem rigid_compactification
    (distinct : ∀ i j, Nonempty (K i ≃ₜ K j) → i = j)
    (rigid : ∀ i (g : K i ≃ₜ K i) x, g x = x) (h : X K ≃ₜ X K) :
    ∀ x, h x = x := by
  have finiteFixed (i : ι) (x : K i) : h (incl K i x) = incl K i x := by
    obtain ⟨⟨j,y⟩,hy⟩ := OnePoint.ne_infty_iff_exists.mp (ne_infty_image K h i x)
    change incl K j y = h (incl K i x) at hy
    have he := component_image h (incl K i x)
    rw [component_pt,← hy,component_pt] at he
    obtain rfl := distinct i j ⟨induced K h he⟩
    rw [← induced_apply K h he x,rigid]
  intro x
  induction x using OnePoint.rec with
  | infty =>
    by_contra hw
    obtain ⟨⟨j,y⟩,hy⟩ := OnePoint.ne_infty_iff_exists.mp hw
    have hh := h.injective ((finiteFixed j y).trans hy)
    exact OnePoint.coe_ne_infty _ hh
  | coe x => exact finiteFixed x.1 x.2

#print axioms rigid_compactification

end OMA.RigidTags
