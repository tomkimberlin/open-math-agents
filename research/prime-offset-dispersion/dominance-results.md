# Per-endpoint domination of the two weighted incidence sums

The Lean theorem `Endpoint.eventually_dominance` assumes the ordinary prime number theorem. For every c>4 and every sufficiently large integer p, it holds simultaneously for every integer N<p. Write A=min(p−N,⌊4p/5⌋). Then

    Σ_{1≤u≤A} |D(p−u)|/(p−u)⁴ ≤ c Σ_{t: dₜ≤A} 1/(p−dₜ)³.

Every index with the same offset contributes a separate term on the right. The endpoint p can be any sufficiently large integer.

For fixed δ>0 and A≥δp, the finite Abel bound gives an absolute error at most 250E/p³, while the integer weight sum is at least A/p³. Substituting the uniform counting error makes the ratio to the integer weight sum arbitrarily small compared with 1/log p. LargePrefix.lean proves this relative estimate. Endpoint.lean joins it to the small-prefix estimate across the full integer range.

The normalized |D(n)| estimate implies |D(n)|log(5n)/n→4. Indeed the correction to |D(n)|log n/n is log(5)|D(n)|/n→0. Hence for uniformly large p, at every n≥p/5 one has |D(n)|/n≤(4+η)/log p. EndpointDominance.lean combines this estimate with the lower factor (1−η)/log p for the index sum, choosing η=(c−4)/(c+1).
