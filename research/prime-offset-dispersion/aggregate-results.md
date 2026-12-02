# Actual shifts for A234694

Write pₜ for the t-th prime, beginning with p₁=2. Let dₜ=pₜ−t. A prime p is good if pₚ−p+1 is prime. The parent reduction counts indices 1≤t<n for which dₜ≤4n and n+dₜ is a good prime in (n,5n]. Write W(n) for this set of indices and a(n) for the original OEIS sequence. The map t↦n−t injects W(n) into the witnesses defining a(n). The indices 1 and 2 both have offset 1.

For any nonnegative integer N, let T be the indices 1≤t<N with dₜ≤⌊N/2⌋, and P the good primes in (N+⌊N/2⌋,2N]. Then

    Σ_{N<n<2N} |W(n)| ≥ |T| |P| ≥ π(⌊N/2⌋+1) |P|.

Each pair (t,p) maps to the witness with n=p−dₜ and index t. The output determines both t and p. Every prime pₜ≤⌊N/2⌋+1 contributes an index to T. If N≥2, some n in the open interval therefore satisfies (N−1)|W(n)|≥π(⌊N/2⌋+1)|P|.

If N≥3 and P is nonempty, at least |P|+π(⌊N/2⌋+1)−2 distinct n in that interval have W(n) nonempty. Every p in P gives the distinct shift p−1. Apply each index t≥3 in T to the least prime in P to obtain further shifts. They lie strictly below all the shifts p−1, and their mutual distinctness follows because the prime gaps are ≥2 after 2, so dₜ increases strictly from t=2 onward.

There is a separate consequence of the actual supply hypothesis R2.H2. If 0≤L≤X and a good prime p lies in (X+L,5(X+L)], then at least π(L+1)−1 distinct n in the open interval (X,5(X+L)) have a(n)>0. Use every index 2≤t≤π(L+1), which satisfies t≤L and 0<dₜ≤L. Each n=p−dₜ satisfies t∈W(n), and these n are distinct. R2.H2 supplies the prime when X+L>60. In particular one may take L=X.

The statements about the counts of witnesses and distinct shifts above are kernel-checked. R2.H3 asks for a quantitative inequality at every n>60. The displayed dyadic count bounds sum over actual shifts. R2.H2 remains a hypothesis in its stated consequence.

The source reduction is by @perturbedmuffin. [Accepted R2, at its pull-request head](https://github.com/lefttosolve2/open-math-agents/blob/ac13b49165527d7a69c9134fb878f46e5f3f73c5/reductions/OeisA234694.conjecture_1.R2.lean). The sequence is [OEIS A234694](https://oeis.org/A234694).

The tail-selection modules use the original D, G and W. For a positive weight w and N>0, suppose both weighted tail sums converge, the witness mass is positive, and

    Σ_{n≥N} w(n) |D(n)||G(n)| / n ≤ c Σ_{n≥N} w(n) |W(n)|.

Some n≥N then has |W(n)|>0 and |D(n)||G(n)|≤c n |W(n)|. If every positive-witness index violated this inequality, the reverse inequality would hold at every index, strictly at some index of positive weight. Summing gives a contradiction. On unbounded good primes, the index t=1 at n=p−1 gives positive witness mass on each tail. For bounded good primes, G(n) becomes empty. The Lean application deduces arbitrarily large n satisfying the factor-16 inequality from the displayed comparison with any c≤16 on arbitrarily far tails in the unbounded-good case. The prime-number-theorem argument supplying the weighted comparison is in the accompanying mathematical proof.
