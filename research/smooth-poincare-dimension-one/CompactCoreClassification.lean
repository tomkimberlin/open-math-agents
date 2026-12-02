import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_smooth_known_cases_R1
import CircleDescent
import MathlibExt.Geometry.Manifold.OneDimensional

/-!
# The smooth Poincaré conjecture in dimension one

We use the finite-chart core and covering-space lifting lemmas of the accepted
R1 reduction by @suyuuki439425-del. The classification of second-countable
one-manifolds applies to the open path component containing the sphere image.
The exponential covering rules out the line alternative on that component.
-/

open Metric Set TopologicalSpace PoincareConjecture
open scoped Manifold ContDiff ContinuousMap
open OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_known_cases_R1
open MathlibExt.Geometry.Manifold.OneDimensionalWanted

namespace OMA.PoincareOne

universe u

private theorem circle_not_contractible : ¬ ContractibleSpace Circle := by
  intro h
  obtain ⟨z, hz⟩ := id_nullhomotopic Circle
  obtain ⟨t, ht⟩ := Circle.exp_surjective z
  let p : C(ℝ, Circle) := ⟨Circle.exp, Circle.exp.continuous⟩
  let q : C(Circle, ℝ) := ContinuousMap.const _ t
  have hconst : p.comp q = ContinuousMap.const _ z := ContinuousMap.ext fun _ => ht
  have hinj := (covering_bijective_of_homotopy_right_inverse p Circle.isCoveringMap_exp q
    (hconst ▸ hz.symm)).injective
  have hperiod : p (2 * Real.pi) = p 0 := Circle.exp_two_pi.trans Circle.exp_zero.symm
  exact (ne_of_gt (mul_pos (by norm_num) Real.pi_pos)) (hinj hperiod)

private theorem sphere_not_contractible : ¬ ContractibleSpace PoincareCircle.StandardCircle := by
  intro h
  exact circle_not_contractible PoincareCircle.toStandardCircle.toHomeomorph.contractibleSpace

/-- Contractibility descends along a homotopy retraction. -/
private theorem contractible_of_retract {S V : Type*} [TopologicalSpace S] [TopologicalSpace V]
    [ContractibleSpace V] (g : C(S,V)) (r : C(V,S))
    (hr : (r.comp g).Homotopic (ContinuousMap.id S)) : ContractibleSpace S := by
  obtain ⟨s, hs⟩ := ((id_nullhomotopic V).comp_left g).comp_right r
  exact (contractible_iff_id_nullhomotopic S).mpr ⟨s, hr.symm.trans hs⟩

/-- A second-countable smooth one-manifold carrying a homotopy retract onto the circle
contains a nonempty compact open component. -/
private theorem compact_open_component {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) X] [IsManifold (𝓡 1) ∞ X]
    [SecondCountableTopology X]
    (g : C(PoincareCircle.StandardCircle, X)) (r : C(X, PoincareCircle.StandardCircle))
    (hr : (r.comp g).Homotopic (ContinuousMap.id _)) :
    ∃ K : Set X, K.Nonempty ∧ IsOpen K ∧ IsCompact K := by
  have : PathConnectedSpace PoincareCircle.StandardCircle := sphere_path_connected (n := 1) (by decide)
  obtain ⟨s⟩ := (inferInstance : Nonempty PoincareCircle.StandardCircle)
  have : LocallyPathConnectedSpace X :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 1)) X
  let V : Opens X := ⟨pathComponent (g s), IsOpen.pathComponent (g s)⟩
  have hg (z : PoincareCircle.StandardCircle) : g z ∈ V := (PathConnectedSpace.joined s z).map g.continuous
  let gV : C(PoincareCircle.StandardCircle, V) := ⟨fun z => ⟨g z, hg z⟩, g.continuous.subtype_mk _⟩
  let rV : C(V, PoincareCircle.StandardCircle) := r.restrict V
  have : PathConnectedSpace V := isPathConnected_iff_pathConnectedSpace.mp isPathConnected_pathComponent
  rcases connected_boundaryless_one_manifold_classification V with ⟨⟨d⟩⟩ | ⟨⟨d⟩⟩
  · have : CompactSpace V := d.symm.toHomeomorph.compactSpace
    exact ⟨V, ⟨g s, hg s⟩, V.isOpen, isCompact_iff_compactSpace.mpr inferInstance⟩
  · have : ContractibleSpace V := d.toHomeomorph.contractibleSpace
    exact (sphere_not_contractible (contractible_of_retract gV rV hr)).elim

/-- Every Hausdorff smooth one-manifold homotopy equivalent to the one-sphere
is diffeomorphic to the standard one-sphere. -/
theorem smooth_poincare_one : PoincareConjecture.SmoothConjectureFor.{u} 1 := by
  intro M _ _ _ _ e
  have : PathConnectedSpace PoincareCircle.StandardCircle := sphere_path_connected (n := 1) (by decide)
  have : PathConnectedSpace M := path_connected_of_homotopy_equiv e
  obtain ⟨U, hU, g, r, hr⟩ := finite_chart_homotopy_core (EuclideanSpace ℝ (Fin 1)) e
  have : CompactSpace M := compact_of_compact_open_piece U (compact_open_component g r hr)
  have : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact
    (EuclideanSpace ℝ (Fin 1)) M
  rcases connected_boundaryless_one_manifold_classification M with ⟨⟨d⟩⟩ | ⟨⟨d⟩⟩
  · exact ⟨d.trans PoincareCircle.toStandardCircle⟩
  · exact (not_compactSpace_iff.mpr (inferInstance : NoncompactSpace (EuclideanSpace ℝ (Fin 1)))
      d.toHomeomorph.compactSpace).elim

end OMA.PoincareOne

#print axioms OMA.PoincareOne.smooth_poincare_one
