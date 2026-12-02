import SurfaceRecognition
import ClassificationOfSurfaces.EvalStatement

/-- Every compact simply connected Hausdorff surface with an atlas modeled on the plane
is homeomorphic to the standard two-sphere. -/
theorem OMA.SurfaceExclusions.simplyConnectedSurface :
    OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1.H4 :=
  OMA.SurfaceExclusions.simplyConnectedSurface_of_classifier
    OMAImportedSF.Topology.ClassificationOfSurfaces.classification_of_surfaces

#print axioms OMA.SurfaceExclusions.simplyConnectedSurface
