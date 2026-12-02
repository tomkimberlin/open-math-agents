import SurfaceTransfer
import TopologicalPoincareTwo
import SurfaceUpgrade

/-! # The exact smooth Poincaré conjecture in dimension two

The topological recognition proof uses SF Lean's classification and the accepted
surface obstruction and homology steps. The smooth upgrade is the theorem of
the DifferentialGeometry contributors. The small-universe transfer is from
the accepted R3 reduction for the known smooth Poincaré cases.
-/

namespace OMA.PoincareAssembly

universe u

/-- An arbitrary-universe Hausdorff smooth surface homotopy equivalent to the
standard two-sphere is diffeomorphic to that sphere with its standard structure. -/
theorem smooth_poincare_two : PoincareConjecture.SmoothConjectureFor.{u} 2 :=
  smooth_of_small (OMA.PoincareTwo.smooth_two_of_topological_two
    OMA.SurfaceExclusions.topologicalPoincareTwo)

end OMA.PoincareAssembly

#print axioms OMA.PoincareAssembly.smooth_poincare_two
