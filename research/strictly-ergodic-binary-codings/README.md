# Strictly ergodic binary approximants from a compact model

Given a homeomorphism of a compact metrizable totally disconnected space with a unique invariant probability of full support, the binary process named by a measurable set can be approximated arbitrarily closely in Ornstein’s distance by stationary binary processes with uniquely ergodic support. The main Lean theorem is `OMA.MO85984.StrictFactor.approx_from_compact_model`.

Ian Morris asked whether this approximation holds for every ergodic stationary binary process. Dominik Kwietniak identified the affirmative answer in Weiss's *Single Orbit Dynamics*, Theorem 4.4′. The Lean theorem here starts from the supplied topological model. Applying it to an arbitrary ergodic process still requires the appropriate representation of that process, for example by the Jewett–Krieger theorem for the aperiodic invertible case. [MathOverflow question and answer](https://mathoverflow.net/questions/85984/density-of-strictly-ergodic-measures-in-the-d-bar-topology) · [Conze, Downarowicz and Serafin, Theorem 1.6](https://arxiv.org/pdf/1503.03286#page=4)

1. `JoiningBound.lean` constructs the stationary joining of two equivariant binary names from their common source. Its mismatch cost at site zero is the measure of label disagreement. Replacing the measured set by a clopen one gives the Ornstein bound. The file covers one-sided and two-sided name bounds.
2. `Empirical.lean` shows that any weak limit of long empirical measures is invariant, including orbit segments with varying starting points.
3. `Factor.lean` uses compactness and the preceding limit theorem to prove uniform convergence of long Birkhoff averages. It proves that every continuous surjective factor of a uniquely ergodic compact metric system has exactly one invariant probability, the pushforward.
4. `CodingSupport.lean` identifies the support of the continuous code’s probability with its compact image and checks equivariance and stationarity. `ModelApproximation.lean` combines the four ingredients for the bilateral binary shift.

## Reproduce

Use a populated formal-conjectures checkout at `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, with Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. All sources are built into a fresh temporary directory. The final audit reports precisely `propext`, `Classical.choice`, and `Quot.sound`.

```sh
bash verify.sh /path/to/formal-conjectures
```
