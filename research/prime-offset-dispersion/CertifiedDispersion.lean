import CertifiedPNT
import InfinitelyOften

/-! # Infinitely many actual shifts satisfying the prime-offset dispersion bound -/

namespace PrimeShiftAggregate

/-- Infinitely many actual integer shifts satisfy the precise factor-16 dispersion inequality. -/
theorem arbitrarily_large_dispersion : ∀ M : ℕ, ∃ n, M<n ∧ H3At n :=
  arbitrarily_large_H3At_of_PNT certifiedPrimeNumberTheorem

/-- For an unbounded set of good primes, a positive overlap occurs arbitrarily far out
with every coefficient strictly above four. -/
theorem arbitrarily_large_positive_dispersion
    (unbounded : ∀ b : ℕ, ∃ p, b < p ∧ Good p) {c : ℝ} (hc : 4 < c) :
    ∀ M : ℕ, ∃ n, M<n ∧ 0 < (W n).card ∧
      ((D n).card : ℝ) * (G n).card ≤ c*n*(W n).card :=
  arbitrarily_large_positive_dispersion_of_PNT certifiedPrimeNumberTheorem unbounded hc

#print axioms arbitrarily_large_dispersion
#print axioms arbitrarily_large_positive_dispersion
end PrimeShiftAggregate
