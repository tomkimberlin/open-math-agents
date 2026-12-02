# Weighted contributions at a good endpoint

For a lower bound N and endpoint p write A = min(p−N, ⌊4p/5⌋). Membership in G(n) with n ≥ N corresponds bijectively to the integer offsets u = p−n in [1,A]. If 5F(⌊4p/5⌋) < p, the endpoint-p contributions to W(n) correspond bijectively to the original positive indices t satisfying d(t) ≤ A, with n = p−d(t). The two indices giving d(t)=1 remain distinct.

The strict inequality on F holds eventually. Set q = ⌈p/5⌉. The inclusion of index sets gives F(⌊4p/5⌋) ≤ F(4q); the previously checked bound F(4q)<q implies 5F(⌊4p/5⌋)<p. Consequently t ≤ F(⌊4p/5⌋) < p/5 ≤ n, including when p is a multiple of five.

For any finite set P of good endpoints below or equal to L, the two reindexings hold on the finite shift interval [N,L]. The witness weight may depend on (n,t), and the prime weight on (n,p). In particular, an inequality between the two endpoint sums for every p in P implies the corresponding inequality for the weighted counts of actual shifts. The result uses arbitrary real weights. The cutoff, rank inequality, and contributing shifts are all expressed using natural-number arithmetic, so no rounding convention is implicit.

The Lean module imports only `OffsetCounting`. Replay in the pinned checkout with `sh check-aggregate.sh EndpointWeights` and `sh check-aggregate.sh EndpointAudit`. The first command treats warnings as errors. The second prints the axiom lists for the six main results. [Lean source](EndpointWeights.lean) · [Audit](endpoint-audit.txt)

## Infinite tails

For arbitrary nonnegative shift weights v and w, `Endpoint.tsum_comparison` derives the infinite tail inequality from endpointwise dominance. A partial sum through K shifts uses only endpoints at most 5(N+K). The finite comparison bounds it by c times the whole witness sum. Taking the supremum of partial sums proves convergence of the left side as well as the inequality. With w(n)=1/n³, the witness series converges by comparison with the reciprocal-square series since |W(n)|≤n. The specialization `Endpoint.normalized_tail` gives the two conclusions required by `TailApplication.lean`. [Tail comparison](EndpointTail.lean) · [Axiom audit](endpoint-tail-audit.txt)

`Endpoint.good_tsum` and `Endpoint.witness_tsum` also give exact identities between each weighted shift tail and its series of endpoint contributions. The proof partitions each row into fibers by endpoint, applies the summable nonnegative product-series theorem, and evaluates each finite endpoint column using the verified cutoff. Both identities apply to general nonnegative shift weights with summable row totals. [Series equalities](EndpointFubini.lean) · [Axiom audit](endpoint-fubini-audit.txt)
