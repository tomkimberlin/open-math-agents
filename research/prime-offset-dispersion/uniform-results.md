# Uniform counting error at integer cutoffs

Assume the usual prime number theorem. For every ε>0 and all sufficiently large integers p, the offset count satisfies, simultaneously for every integer 0≤u≤p,

    |F(u) log(p)/p − u/p| < ε,
    |F(u) − u/log(p)| ≤ ε p/log(p).

The Lean proof establishes the first result for every nonnegative function f on the nonnegative integers satisfying f(u)log(u)/u→1. For positive u≤p, expand the normalized error as

    (u/p)[f(u)log(u)/u−1] + (f(u)/p)log(p/u).

The second term lies between zero and f(u)/u by log(p/u)≤p/u. The first term has absolute value at most |f(u)log(u)/u−1|. Both upper bounds tend to zero as u increases. For each of the finitely many remaining u, log(p)/p→0 gives the required convergence.

The same module checks the one-sided lower estimate F(u)log(p)≥(1−ε)u simultaneously for 1≤u≤p. At sufficiently large u this follows from the normalized asymptotic and log(p)≥log(u). For the finitely many small positive u, F(u)≥1 and log(p) tends to infinity.
