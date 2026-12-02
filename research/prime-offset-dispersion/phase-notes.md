# Cyclic translations of the indexed offsets

The parent reduction is [R2 by @perturbedmuffin](https://github.com/lefttosolve2/open-math-agents/pull/128949). Its third hypothesis requires a lower bound for one prescribed translation at each n > 60.

Fix n and put m = 4n. Map every eligible offset index t to d(t)−1 modulo m and every good prime p to p−n−1 modulo m. Let W_s count indices t whose first residue, translated by s, belongs to the second set. Since 1 ≤ d(t) ≤ 4n and n < p ≤ 5n, W₀ is exactly the count in H3, including repeated offsets.

Write B = |D||G|. Each indexed pair (t,p) contributes to precisely one phase, so ΣW_s = B. The second moment E = ΣW_s² counts ordered pairs of such pairs with equal phase. The integer variance identity is Σ(mW_s−B)² = m²E−mB². If b phases satisfy 4mW_s < B, then 9B²b ≤ 16(m²E−mB²). The imported H3 is equivalent to the assertion that zero is outside this exceptional set at every admissible n. Determining which phases are exceptional requires information beyond these two moments.

At n=61, the first eligible index, |D|=60, |G|=17, W₀=6 and W₄₃=0. Thus the prescribed phase satisfies H3, while phase 43 fails the analogous inequality. This rules out an all-phase strengthening. The Python census checks all 244 phases by two methods and gives E=4,930 and 11 exceptional phases. At n=226 it gives |D|=180, |G|=36, W₀=2, E=51,294 and five exceptional phases, including W₂₅₁=0.

## Reproduction

Run the package replay script to recheck the phase certificates and axiom audit. The standalone `phase_census.py` verifies complete finite phase counts using Python’s standard library.
