import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_smooth_known_cases_R3

/-! # Transport smooth sphere recognition from the small universe in every dimension -/

open scoped Manifold ContDiff ContinuousMap
open PoincareConjecture Metric
open OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_known_cases_R3

namespace OMA.PoincareAssembly

universe u

/-- A manifold homotopy equivalent to a small sphere is small, so smooth sphere
recognition at universe zero implies smooth recognition in every universe.
This proof specializes the universe transport from the accepted R3 reduction. -/
theorem smooth_of_small {n : ℕ} (small : SmoothConjectureFor.{0} n) :
    SmoothConjectureFor.{u} n := by
  intro M _ _ _ _ h
  classical
  let E := EuclideanSpace ℝ (Fin n)
  let _ : Small.{0} M := small_of_small_homotopy_model E _ M h
  let N := Shrink.{0} M
  let q : N ≃ M := (equivShrink M).symm
  let _ : TopologicalSpace N := TopologicalSpace.induced q inferInstance
  let e : N ≃ₜ M :=
    { toEquiv := q
      continuous_toFun := continuous_induced_dom
      continuous_invFun := continuous_induced_rng.mpr (by simpa using (continuous_id : Continuous (id : M → M))) }
  let _ : T2Space N := e.isEmbedding.t2Space
  obtain ⟨chartN, smoothN, ⟨d⟩⟩ := transport_smooth_atlas (n := n) e
  obtain ⟨s⟩ := small N (e.toHomotopyEquiv.trans h)
  exact ⟨d.symm.trans s⟩

abbrev StandardTwoSphere := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- Topological recognition in the project's universe, together with smooth uniqueness
for the two-sphere, suffices for smooth recognition in arbitrary universes. -/
theorem smooth_two_of_recognition (topological : ConjectureFor 2)
    (smooth : ∀ (M : Type) [TopologicalSpace M] [T2Space M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M],
      (M ≃ₜ StandardTwoSphere) → Nonempty (StandardTwoSphere ≃ₘ⟮𝓡 2, 𝓡 2⟯ M)) :
    SmoothConjectureFor.{u} 2 := by
  apply smooth_of_small
  intro M _ _ _ _ e
  obtain ⟨h⟩ := topological M e
  obtain ⟨d⟩ := smooth M h
  exact ⟨d.symm⟩

end OMA.PoincareAssembly

#print axioms OMA.PoincareAssembly.smooth_two_of_recognition
