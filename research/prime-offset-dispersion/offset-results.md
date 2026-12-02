# Prime counting and the offset count

Let F(x) count all positive indices t with pₜ−t≤x, including both copies of the offset 1. The formal definition uses a finite search through x+1. Strict growth of the offsets from t=2 gives t≤(pₜ−t)+1, so the finite search includes every qualifying index.

For every nonnegative integer x, the Lean proof gives π(x+1)≤F(x). For any real C>1, it gives F(x)≤π(⌊Cx⌋) for all sufficiently large x. If Cπ(p)≤(C−1)p for p≥T and x≥T, then every index with dₜ≤x has pₜ≤Cx. The proof derives the density inequality for every C>1 from the pin’s Chebyshev estimate. It also proves F(4n)<n eventually, whence |D(n)|=F(4n) eventually. [Pinned Chebyshev bound](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/NumberTheory/Chebyshev.lean#L802)

The separate ConditionalPNT module takes the ordinary normalized prime number theorem as its explicit premise, namely π(⌊x⌋)log(x)/x→1 as real x→∞. From this it proves F(n)log(n)/n→1 and |D(n)|log(n)/n→4. The first proof bounds the upper limit by every C>1 using the eventual squeeze above. The second uses the already verified eventual identity at 4n. No external PNT development is part of the replay.
