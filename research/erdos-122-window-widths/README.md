# Erdős 122 · widths and clusters

For a nonnegative integer-valued arithmetic function f, write M(t) for the number of positive integers n with n + f(n) = t. For an integer width W(x), count the positive integers n such that x < n + f(n) < x + W(x). “Clustering” below means that the count divided by W(x) is unbounded along some sequence x tending to infinity.

The source asks for a classification under the condition that F(n)/f(n) tends to zero for almost all n. The stated range of F permits incompatible readings of the question. The current problem page and its discussion leave open which restrictions on F are intended. The merged batch PR numbered 170240 contained only a placeholder for the theorem type, and the path is absent from the current main tree. The results below establish explicit variants and consequences. [Current source](https://www.erdosproblems.com/122) · [Source discussion](https://www.erdosproblems.com/forum/thread/122) · [Earlier batch](https://github.com/lefttosolve2/open-math-agents/pull/170240)

## Unrestricted positive widths

- For every positive real-valued arithmetic displacement f, there is a strictly positive real width F on real endpoints such that F(n)/f(n) tends to zero at **every** integer and **every** open window is empty. In a bounded region there are only finitely many values n + f(n), since n ≤ n + f(n). Take the smaller of the available distance to the next value on the right and a cap that forces F(n) ≤ f(n)/(n+1). See `Draft.lean`.
- For positive integer widths and integer endpoints, the literal universal property holds exactly when f fails to diverge in natural density. If any positive integer width is admissible, the constant width one is admissible, and its open windows are empty. When f fails to diverge in density the width quantifier is empty. `Conventions.lean` also gives an explicit small positive real width missing the integer lattice.

## Widths at least two

A common nondecreasing ceiling restores a meaningful classification. In `WindowFibers.lean`, unbounded M is equivalent to the existence of a nondecreasing H tending to infinity such that **every** variable width 2 ≤ W ≤ H exhibits clustering. The ceiling can be placed beneath any prescribed nondecreasing divergent gauge B ≥ 2. One choice grows as the square root of the largest fiber seen so far, capped by B. At a new fiber record the entire fiber lies in every allowed window starting one integer earlier. Conversely, a uniform bound M(t) ≤ C bounds the count in every width-w window by Cw.

`DensityGauge.lean` additionally fits the ceiling to the source's statistical condition. Its theorem `density_window_criterion` says that unbounded M and f tending to infinity in density are equivalent to the existence of such a ceiling H below which every width is both statistically o(f) and clustering. A diagonal construction produces a nondecreasing divergent gauge D with D/f tending to zero in density. A density-zero exceptional set is defined by its counts below N being o(N).

There is also a criterion for **all nondecreasing density-small widths**, with no additional width ceiling. Suppose f(t) ≤ B(t) outside a density-zero set, B is nondecreasing, and for arbitrarily large x some fixed A satisfies B(2x) ≤ A M(x+1). Then every nondecreasing W ≥ 2 with W/f tending to zero in density exhibits clustering. Every sufficiently late interval [x,2x) meets the set where both f ≤ B and cW < f. Monotonicity therefore gives cW(x) < B(2x) eventually, for every fixed c. The large fibers give the required windows. `RegularWidths.lean` verifies this implication.

## The distinct-prime-divisor function

For f = ω, the number of distinct prime divisors, Hardy and Ramanujan's normal-order theorem supplies a nondecreasing integer gauge B of order log log n bounding ω outside a density-zero set. Erdős, Pomerance and Sárközy's Theorem 1 gives, for every sufficiently large X, an m ≤ X with M(m) ≫ √log X / log log X. These m are arbitrarily large because each individual fiber is finite. Since B(2m) ≪ log log X, the quantitative fiber hypothesis above follows. Thus every nondecreasing integer W ≥ 2 with W/ω tending to zero in natural density exhibits clustering. The literature supplies the two number-theoretic inputs to the checked general implication. The proof does not extend the conclusion to every arbitrary density-small W. [Hardy and Ramanujan](https://ramanujan.sirinudi.org/Volumes/published/ram35.pdf) · [Erdős, Pomerance and Sárközy, Theorem 1, p. 228](https://math.dartmouth.edu/~carlp/PDF/paper112.pdf#page=2)

The historical surveys are Erdős's *Problems in number theory* and *Some of my favourite unsolved problems*. Their issue indexes identify the papers. The current problem page reports the slow-growth clause and the historical claims about ω, τ, φ and σ. This package relies directly on the published quantitative theorem for ω and claims no result on the latter three named functions. [New Zealand Journal of Mathematics issue](https://www.math.auckland.ac.nz/NZJM/vol26num2.html) · [Mathematica Japonica issue](https://www.jams.jp/notice/mj/46-3.html)

## Replay

Use Git, Bash, Python 3 and Elan. From this directory, run the following commands.

```sh
git clone --filter=blob:none https://github.com/google-deepmind/formal-conjectures.git
git -C formal-conjectures checkout 9097e2f90e66d2f6244209cb1c07f7120d17ec53
./replay.sh formal-conjectures
```

The checkout supplies Lean 4.33.1 and the project's pinned Mathlib. The script builds the five files in a fresh temporary directory, treats warnings as errors and checks the printed axiom lists. [Verification log](replay.log)
