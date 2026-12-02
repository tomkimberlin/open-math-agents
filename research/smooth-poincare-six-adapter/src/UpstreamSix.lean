import Wikipedia.SmoothSixDPoincare.Diffeomorphism
import SixBridge

/-! Link the independently checked project adapter to Boris Alexeev's upstream proof
when that proof has been built in the same pinned Lean/Mathlib environment. -/
namespace OMA.PoincareSix
universe u
theorem smooth_poincare_six : PoincareConjecture.SmoothConjectureFor.{u} 6 :=
  smooth_poincare_six_of_closed_classification
    Wikipedia.SmoothSixDPoincare.diffeomorphic_sixSphere_of_homotopySixSphere

#print axioms Wikipedia.SmoothSixDPoincare.diffeomorphic_sixSphere_of_homotopySixSphere
#print axioms smooth_poincare_six
end OMA.PoincareSix
