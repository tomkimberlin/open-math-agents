import SurfaceTransfer
import OneSphereCompactH1
import OMAReductions.R_PoincareConjecture_poincare_conjecture_R3

/-! # The project three-dimensional question from compact smooth recognition

The compactness input is the already-proved R1.H1 of the smooth known cases.
The simple connectivity input is the merged R3 proof for the standard three-sphere.
-/

open scoped Manifold ContDiff ContinuousMap
open PoincareConjecture Metric
open OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_known_cases_R1

namespace OMA.PoincareAssembly

universe u

abbrev ThreeSphere := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- This hypothesis is the precise compact simply connected smooth conclusion
of the surgery endgame, specialized to the small universe. -/
theorem smooth_three_of_compact_recognition
    (recognize : ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
      [SimplyConnectedSpace M], Nonempty (M ≃ₘ⟮𝓡 3, 𝓡 3⟯ ThreeSphere)) :
    SmoothConjectureFor.{u} 3 := by
  have hn : 3 ∈ SmoothTrueValues := by simp [SmoothTrueValues]
  apply smooth_of_small
  intro M _ _ _ _ e
  have : SimplyConnectedSpace ThreeSphere :=
    OMA.R_PoincareConjecture_poincare_conjecture_R3.SphereLoops.sphere_simplyConnected
  have : SimplyConnectedSpace M := e.simplyConnectedSpace
  obtain ⟨U, _, g, r, hr⟩ := finite_chart_homotopy_core (EuclideanSpace ℝ (Fin 3)) e
  have : CompactSpace M := compact_of_compact_open_piece U
    (compact_open_piece_from_second_countable OMA.solution hn g r hr)
  exact recognize M

end OMA.PoincareAssembly

#print axioms OMA.PoincareAssembly.smooth_three_of_compact_recognition
