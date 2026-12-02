# Prime terms shared by OEIS A281312 and A258429

A281312 asks for the positive integers $p$ for which $\sigma(4(p-1))$ is prime. Its comment conjectures that its prime terms belong to A258429 and lists 2, 5, 17 and 65537. A258429 is defined as the primes $p$ satisfying $p-1=(\tau(p-1)-1)^k$ for some nonnegative integer $k$. Its own entry conjectures finiteness. The accepted Left to Solve statement identifies the prime terms with the four-element set. These claims lead to different conditions on hypothetical further primes. [A281312, including Greathouse's 2017 characterization](https://oeis.org/A281312) · [A258429 and its defining property](https://oeis.org/A258429) · [Accepted statement](https://github.com/lefttosolve2/open-math-agents/blob/f9c7f862cd9fc2a2df4f1eb64bc847736e2d5328/statements/oeis-a281312.lean)

Write $F_t=2^{2^t}+1$ and $M_q=2^q-1$. The accepted reduction proves that $p$ belongs to A281312 exactly when $p=2^e+1$ and $M_{e+3}$ is prime. A prime of that form, apart from $p=2$, must have $e=2^t$. The reduction's H1 asks that $F_t$ and $M_{2^t+3}$ are never simultaneously prime for $t\ge5$. [Accepted reduction by @GoodBadBitcoin](https://github.com/lefttosolve2/open-math-agents/pull/87524)

## What Lean proves

- A prime $F_t$ belongs to A258429 exactly when $t$ is a power of two. Indeed, $\tau(F_t-1)=2^t+1$. The defining exponential identity becomes $2^t=tk$, which means $t\mid 2^t$. The result includes $t=0$, where the condition fails.
- The literal inclusion of prime A281312 terms in A258429 is equivalent to the claim that every jointly prime pair at $t\ge5$ has $t=2^u$. If $u$ is odd then $t\equiv2\pmod3$, giving $7\mid 2^t+3$. Since $2^t+3>7$, its Mersenne number is composite. Thus a joint prime pair satisfying the literal inclusion must have $t=4^j$.
- The accepted H1 is equivalent to the conjunction of the literal inclusion and the absence of joint prime pairs at $t=4^j\ge5$. This identifies the additional cases required by the accepted statement.
- Unconditionally, outside the four listed values, the two OEIS sets have precisely those common terms $F_{4^j}$ with $j\ge2$ for which both $F_{4^j}$ and $M_{2^{4^j}+3}$ are prime. Existence of a further such term remains unresolved. The kernel-checked counting consequence bounds the number of common terms up to $F_{4^J}$ by $J+3$ for every $J\ge2$.

The finite child of the project's second reduction tests indices below 1024. Its two pending proof submissions at the time of this audit both change that child file. The universal H1 has its own proof path. [Second reduction](https://github.com/lefttosolve2/open-math-agents/pull/113744) · [Finite child PR 166286](https://github.com/lefttosolve2/open-math-agents/pull/166286) · [Finite child PR 166653](https://github.com/lefttosolve2/open-math-agents/pull/166653)

## Replay and attribution

Run `./replay.sh /path/to/formal-conjectures` on the project pin. It checks the two upstream source blobs, creates a fresh build directory, compiles the accepted statement and reduction, and checks the new proofs with warnings as errors. The imported statement contains its original conjectural placeholder. The axiom reports for the new theorems exclude it.

Sudharsan Rajendiran is credited in the accepted A281312 statement. The accepted reduction and its `mem_S` equivalence are by @GoodBadBitcoin. Their sources are reproduced verbatim in `upstream/` with the original license and notice. `SourceCriterion.lean` supplies the comparison with A258429.


## Excluding common terms

The seven periodic divisors in the accompanying Lean sieve exclude 1,476 of the 2,520 classes for the exponent index $j$. Lean also excludes $2\le j\le8$ individually. These results concern the extra intersection terms characterized above. [Periodic classes, finite witnesses, and factor credits](PowerIndexSieve.md) · [Lean corollary combining both arguments](ExtendedPowerSieve.lean)

An exact GMP computation extends the individual exclusions to $2\le j\le13$. At $j=9$ the Mersenne exponent is $E=2^{262144}+3$. The residue of $2^{E-1}$ modulo $E$ has low 32 bits 4069297605, so Fermat's little theorem proves $E$ composite. The remaining new indices $10,11,12,13$ give proper divisors $19,79,7549,19$. Consequently an additional common prime would first be possible at a Fermat index $t=4^j$ with $j\ge14$, hence $t\ge268435456$. The calculation makes no assertion that such a prime exists. The stronger project conjecture also includes hypothetical prime terms outside this intersection.

For the arithmetic replay use C++17 and GMP. Compile with `c++ -O3 -std=c++17 verify-finite.cpp -lgmpxx -lgmp -o verify-finite` and run `./verify-finite`. On installations outside the standard search path, supply GMP's include and library directories. The checker uses direct modular exponentiation. A separate local check of the large residue used repeated squaring and the reduction $2^{262144}\equiv-3\pmod E$.
