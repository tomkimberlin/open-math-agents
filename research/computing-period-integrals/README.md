# Two computations of periods

Daniil Rudenko asked for additional approaches that restrict which functions or constants can occur as the answer to an integral. These two worked examples give exact computations by series and by a parameter differential equation. The results are contributions to that discussion. [Original question](https://mathoverflow.net/questions/332387) · [Beukers, A note on the irrationality of ζ(2) and ζ(3), Lemma 1](https://doi.org/10.1112/blms/11.3.268) · [NIST DLMF §19.5](https://dlmf.nist.gov/19.5)

## Rational double integrals

For a rational polynomial P in two variables let I(P) be its integral over the unit square against 1/(1−xy). Write Iₘₙ for the integral when P=xᵐyⁿ. Expanding the geometric series and integrating gives the convergent series with terms 1/((j+m+1)(j+n+1)) for j≥0. Absolute integrability is proved, including at the singular corner in the sense of Lebesgue integration. When m=n the answer is ζ(2) minus the finite sum of 1/k² from k=1 through m. When m<n it is (Hₙ−Hₘ)/(n−m), and the answer is symmetric in m,n. Here H₀=0. [Integral and convergence](BeukersMoments.lean) · [Moment formulas](MomentValues.lean)

For every P the algorithm returns rational numbers A,B with I(P)=A+Bπ²/6. The coefficient B is the sum of all diagonal coefficients of P. Every such pair A,B occurs, already for P=Ax+B. The integral is irrational exactly when that diagonal sum is nonzero. Thus different monomials can cancel the irrational contribution. For example I(1−xy)=1 and I(1+xy)=π²/3−1. [Polynomial algorithm](PolynomialPeriods.lean) · [Exact range and rationality criterion](PeriodRange.lean)

The finite moment calculation is classical. Our Lean proof of the scalar irrationality of π²/6 adapts the analytic lemmas of Bhavik Mehta’s Mathlib formalization of Cartwright’s proof. A two-step integer recurrence under the assumption that (π/2)² is rational forces a positive sequence of integers to tend to zero. The algebraic coefficient test then applies to every finite input. [Irrationality proof and source credits](IrrationalZetaTwo.lean) · [Apache 2.0 license](LICENSE)

## An elliptic integral

For K(m), the integral of (1−m sin² θ)⁻¹ᐟ² from 0 to π/2, differentiating under the integral twice and integrating an explicit θ-derivative gives 4m(1−m)K″+4(1−2m)K′−K=0 at every real m<1. The initial data are K(0)=π/2 and K′(0)=π/8. Direct binomial expansion also computes the integral for |m|<1. The normalized coefficient at degree n is binom(2n,n)²/16ⁿ. At m=1/4, four terms give 17577/16384 for 2K/π with error at most 1225/3145728. [Differential equation and certificate](EllipticPeriod.md) · [Rational approximation algorithm](EllipticSeries.md) · [Classical series](https://dlmf.nist.gov/19.5.E1)

## Verification

From this directory run the commands below with a built Formal Conjectures checkout at 9097e2f90e66d2f6244209cb1c07f7120d17ec53, Lean 4.33.1 and Mathlib at 0df444a360eaa60ab8c11dca51a86af692955474. Each replay builds all seven modules in an empty output directory before auditing 21 declarations. [Replay script](replay.sh) · [Axiom report](axioms.txt)

```sh
sh replay.sh /absolute/path/to/formal-conjectures > checked.txt
diff -u axioms.txt checked.txt
```
