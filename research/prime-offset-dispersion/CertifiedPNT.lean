import PrimeNumberTheoremAnd.Consequences
import UpstreamPNT

namespace PrimeShiftAggregate
/-- The matching Lean Prime Number Theorem project discharges the normalised input. -/
theorem certifiedPrimeNumberTheorem : PrimeNumberTheoremInput :=
  primeNumberTheoremInput_of_pi_alt' pi_alt'
#print axioms certifiedPrimeNumberTheorem
end PrimeShiftAggregate
