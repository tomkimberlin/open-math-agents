import HomologyH1
import HomologyH2
import HomologyH3
import ClosedSurfaceTheorem

/-! The topological two-dimensional Poincaré theorem, in the exact Formal Conjectures form. -/

/-- A Hausdorff surface modeled on the plane that is homotopy equivalent to the standard
two-sphere is homeomorphic to it. -/
theorem OMA.SurfaceExclusions.topologicalPoincareTwo : PoincareConjecture.ConjectureFor 2 :=
  OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1.main
    OMA.SurfaceExclusions.sphereHomology OMA.SurfaceExclusions.noncompactVanishing
    OMA.SurfaceExclusions.sphereSimplyConnected OMA.SurfaceExclusions.simplyConnectedSurface

#print axioms OMA.SurfaceExclusions.topologicalPoincareTwo
