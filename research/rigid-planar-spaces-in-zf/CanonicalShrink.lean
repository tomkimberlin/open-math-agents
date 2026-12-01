import Mathlib

open Set TopologicalSpace

namespace OMA.FiniteBase

/-- The stages are cumulative. Individual finite bases need not be ordered or enumerated. -/
structure Layers (X : Type*) [TopologicalSpace X] where
  stage : ℕ → Set (Set X)
  finite : ∀ n, (stage n).Finite
  mono : Monotone stage
  basis : IsTopologicalBasis (⋃ n, stage n)

variable {X : Type*} [TopologicalSpace X] (B : Layers X)

/-- The union of *all* elements available at stage n whose closures fit in V. -/
def core (V : Set X) (n : ℕ) : Set X := ⋃₀ {U | U ∈ B.stage n ∧ closure U ⊆ V}

theorem core_open (V : Set X) (n : ℕ) : IsOpen (core B V n) :=
  isOpen_sUnion fun _ h => B.basis.isOpen (mem_iUnion.mpr ⟨n,h.1⟩)

theorem core_closure (V : Set X) (n : ℕ) : closure (core B V n) ⊆ V := by
  have hf : {U | U ∈ B.stage n ∧ closure U ⊆ V}.Finite :=
    (B.finite n).subset fun _ h => h.1
  rw [core,hf.closure_sUnion]
  exact iUnion₂_subset fun _ h => h.2

theorem core_mono (V : Set X) : Monotone (core B V) := by
  intro i j hij x hx
  obtain ⟨U,⟨hU,hc⟩,hxU⟩ := hx
  exact ⟨U,⟨B.mono hij hU,hc⟩,hxU⟩

theorem exists_stage [RegularSpace X] {F V : Set X} (hF : IsCompact F) (hV : IsOpen V)
    (hFV : F ⊆ V) : ∃ n, F ⊆ core B V n := by
  apply hF.elim_directed_cover _ (core_open B V) _ (core_mono B V).directed_le
  intro x hx
  obtain ⟨U,hU,hxU,hc⟩ := B.basis.exists_closure_subset (hV.mem_nhds (hFV hx))
  obtain ⟨n,hn⟩ := mem_iUnion.mp hU
  exact mem_iUnion.mpr ⟨n,U,⟨hn,hc⟩,hxU⟩

noncomputable def shrink (F V : Set X) : Set X :=
  core B V (sInf {n | F ⊆ core B V n})

theorem shrink_spec [RegularSpace X] {F V : Set X} (hF : IsCompact F) (hV : IsOpen V)
    (hFV : F ⊆ V) :
    IsOpen (shrink B F V) ∧ F ⊆ shrink B F V ∧ closure (shrink B F V) ⊆ V := by
  have hex := exists_stage B hF hV hFV
  exact ⟨core_open B V _,Nat.sInf_mem hex,core_closure B V _⟩

#print axioms shrink_spec

end OMA.FiniteBase
