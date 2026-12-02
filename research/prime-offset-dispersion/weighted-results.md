# A finite bound for weighted prime offsets

Write F(u) for the number of positive indices t with pₜ−t≤u. Suppose |F(u)−cu|≤E at every integer u from 0 through A. For any nonnegative function g that is nondecreasing through A, Lean proves

    |Σ_{t: pₜ−t≤A} g(pₜ−t) − c Σ_{u=1}^A g(u)| ≤ 2 E g(A).

The first sum is over indices, so both occurrences of offset 1 contribute. Put H(u)=F(u)−cu. Summation by parts expresses the difference as H(A)g(A) minus the sum of H(u)[g(u+1)−g(u)] for 0≤u<A. The bound follows because these nonnegative increments sum to g(A)−g(0).

For g(u)=(p−u)⁻³ with p>0 and 5A≤4p, the verified bound is 250E/p³. The integer reference sum is at least A/p³. Thus at A≥δp the absolute error divided by the reference sum is at most 250E/(δp). In particular E=o(p/log p) gives o(1/log p) uniformly on that range. The modules verify the finite bounds; the asymptotic CDF estimate supplying E comes from the written prime number theorem argument.
