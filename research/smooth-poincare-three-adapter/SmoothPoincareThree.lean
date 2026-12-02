import ThreeTransfer
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Skeleton.PoincareEndgame

/-! # Smooth three-sphere recognition from the Ricci surgery endgame -/

namespace OMA.PoincareAssembly

universe u

theorem smooth_poincare_three : PoincareConjecture.SmoothConjectureFor.{u} 3 :=
  smooth_three_of_compact_recognition
    DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.smoothPoincareConjecture_holds

end OMA.PoincareAssembly

#print axioms OMA.PoincareAssembly.smooth_poincare_three
