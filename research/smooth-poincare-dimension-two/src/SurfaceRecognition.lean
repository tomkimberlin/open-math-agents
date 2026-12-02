import ClassificationAdapter
import SurfaceExclusionsH2
import SurfaceExclusionsH3

namespace OMA.SurfaceExclusions

/-- Sphere recognition conditional only on the concrete SF Lean classification theorem. -/
theorem simplyConnectedSurface_of_classifier (h : SFClassifier) :
    R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1.H4 :=
  R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4.main
    (h1_of_classifier h) loopExclusions diskExclusion

end OMA.SurfaceExclusions

#print axioms OMA.SurfaceExclusions.simplyConnectedSurface_of_classifier
