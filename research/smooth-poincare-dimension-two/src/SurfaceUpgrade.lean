import FormalConjectures.Millennium.Poincare
import DifferentialGeometry.Topology.Manifold.SphereDiffeomorph

/-! The sphere-smoothing theorem of the DifferentialGeometry contributors,
introduced by liao9yuan in commit e290b2f1d, in the direction used by the
Formal Conjectures smooth Poincaré statement. -/

open Metric
open scoped Manifold ContDiff ContinuousMap
universe u

namespace OMA.PoincareTwo

theorem diffeomorphic_of_homeomorphic
    {M : Type u} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M]
    (h : Nonempty (M ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    Nonempty (M ≃ₘ⟮𝓡 2, 𝓡 2⟯ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  obtain ⟨h⟩ := h
  exact h.nonempty_diffeomorph_sphere.map fun d => d.symm

theorem smooth_two_of_topological_two
    (h : PoincareConjecture.ConjectureFor 2) :
    PoincareConjecture.SmoothConjectureFor.{0} 2 := by
  intro M _ _ _ _ e
  exact diffeomorphic_of_homeomorphic (h M e)

end OMA.PoincareTwo

#print axioms Homeomorph.nonempty_diffeomorph_sphere
#print axioms OMA.PoincareTwo.diffeomorphic_of_homeomorphic
#print axioms OMA.PoincareTwo.smooth_two_of_topological_two
