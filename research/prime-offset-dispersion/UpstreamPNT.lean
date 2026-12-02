import ConditionalPNT
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

/-! Convert the exact statement of `pi_alt'` from the Lean Prime Number Theorem
project's `PrimeNumberTheoremAnd.Consequences` to the normalized offset-count input. -/
namespace PrimeShiftAggregate
open Filter Asymptotics
open scoped Topology

theorem primeNumberTheoremInput_of_pi_alt'
    (h : (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ)) ~[atTop] (fun x => x / Real.log x)) :
    PrimeNumberTheoremInput := by
  have hg : ∀ᶠ x : ℝ in atTop, x / Real.log x ≠ 0 := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    exact div_ne_zero (by linarith) (Real.log_pos hx).ne'
  apply ((isEquivalent_iff_tendsto_one hg).mp h).congr'
  filter_upwards with x
  change (Nat.primeCounting ⌊x⌋₊ : ℝ) / (x / Real.log x) =
    (Nat.primeCounting ⌊x⌋₊ : ℝ) * Real.log x / x
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

#print axioms primeNumberTheoremInput_of_pi_alt'

end PrimeShiftAggregate
