import WalshData
import SerialTree

namespace LightsOutBounds.N4

theorem infeasible : Infeasible signs 0 parity bounds := by
  intro x hx _ _
  have h := hx 0
  change 1 ≤ x 0 ∧ x 0 ≤ -1 at h
  omega

end LightsOutBounds.N4
#print axioms LightsOutBounds.N4.infeasible
