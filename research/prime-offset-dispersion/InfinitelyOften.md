# The dispersion inequality holds for infinitely many actual shifts

Let $p_t$ be the $t$-th prime, starting with $p_1=2$, and put $d_t=p_t-t$. Let $S$ be any set of positive integers. Write

$$
 D(n)=\#\{1\le t<n:d_t\le4n\},\qquad
 G(n)=\#(S\cap(n,5n]),\qquad
 W(n)=\#\{1\le t<n:d_t\le4n,\ n+d_t\in S\}.
$$

The counts use indices $t$, so both occurrences of $d_1=d_2=1$ contribute. The Left to Solve reduction takes $S=\{p:p\text{ and }p_p-p+1\text{ are prime}\}$. Its H3 asks for $D(n)G(n)\le16nW(n)$ at **every** integer $n>60$. [Sun's original problem](https://oeis.org/A234694) · [Accepted reduction by @perturbedmuffin](https://github.com/lefttosolve2/open-math-agents/pull/128949)

**Theorem.** For every infinite $S$ and every $\epsilon>0$, there exist arbitrarily large integers $n$ with $W(n)>0$ and
$$D(n)G(n)\le (4+\epsilon)nW(n).$$
Consequently H3 holds for infinitely many actual $n$, unconditionally. When the good-prime set is finite, $G(n)=0$ for all sufficiently large $n$. The theorem leaves open the requested pointwise inequality and whether the good-prime set is infinite.

The constant 4 is best possible in the theorem for arbitrary infinite sets. Taking $S=\mathbb N$ gives $G(n)=4n$ and $W(n)=D(n)$ for every $n>1$.

## Counting prime offsets

Write $F(x)=\#\{t:d_t\le x\}$. The prime number theorem gives
$$F(x)\sim x/\log x.$$
Indeed $p_t\le x+1$ implies $d_t\le x$. Conversely $t=\pi(p_t)=o(p_t)$, so, for every $\eta>0$, $d_t\le x$ implies $p_t\le(1+\eta)x$ for all sufficiently large $t$. Squeeze between the two prime counts and let $\eta$ decrease to zero. The offsets are nondecreasing. Thus $F(4n)<n$ eventually, at which point $D(n)=F(4n)$. In particular, uniformly for $p/5\le n<p$ as $p$ increases,
$$D(n)/n=(4+o(1))/\log p.$$
The variable $p$ in the remainder of the proof may be any member of $S$. [Prime-counting estimates, P. Dusart](https://arxiv.org/abs/1002.0442)

## A uniform estimate up to the moving endpoint

For every integer $1\le A\le4p/5$ one has the uniform lower bound
$$
\sum_{d_t\le A}(p-d_t)^{-3}\ \ge\
\frac{1-o(1)}{\log p}\sum_{u=1}^A(p-u)^{-3}.\tag{1}
$$
Here the error tends to zero as $p\to\infty$, uniformly in $A$.

Fix $0<\delta<1/2$. When $A\le\delta p$, the left side is at least $p^{-3}F(A)$ and the unscaled integer sum on the right is at most $A p^{-3}(1-\delta)^{-3}$. Uniformly for $1\le A\le p$, $F(A)\ge(1-o(1))A/\log p$. To see this, use $F(A)\sim A/\log A$ for large $A$ and $F(A)\ge1$ on any remaining fixed finite interval. In the small-endpoint range the ratio in (1), after multiplying the numerator by $\log p$, therefore has lower limit at least $(1-\delta)^3$.

For $\delta p\le A\le4p/5$, put $H_p(x)=(\log p/p) F(px)$ on $0\le x\le4/5$. The asymptotic for $F$ gives $H_p(x)\to x$ at every point, including zero. This convergence is uniform: choose a fixed finite mesh, use monotonicity between the mesh points, and then let the mesh width decrease to zero. Consequently $E_p=\max_{0\le u\le4p/5}|F(u)-u/\log p|=o(p/\log p)$. For $g(u)=(p-u)^{-3}$, finite summation by parts bounds the difference between $\sum_{d_t\le A}g(d_t)$ and $(1/\log p)\sum_{u=1}^A g(u)$ by $2E_p g(A)\le250E_p/p^3$. Indeed the endpoint error is at most $E_p g(A)$ and the increments of the increasing weight telescope to at most $g(A)$. The reference sum is at least $A/(p^3\log p)$, giving a relative error at most $250E_p\log p/(\delta p)=o(1)$. The finite inequality for the actual offsets is also proved in Lean. [Finite weighted estimate](WeightedOffsets.lean)

Letting $\delta$ decrease to zero proves (1).

## Summing over endpoints

Fix an integer $N$ and consider all $n\ge N$. For an individual $p\in S$ with $p>N$, write
$$ A=\min\{p-N,\lfloor4p/5\rfloor\}. $$
The integers $n\ge N$ satisfying $n<p\le5n$ correspond exactly to the differences $u=p-n$ with $1\le u\le A$. For every sufficiently large $p$, each $d_t\le A$ has $t\le F(4p/5)<p/5\le p-d_t$. Thus these occurrences of $d_t$ correspond exactly to the witnesses counted for this $p$, including the strict condition $t<n$.

Weight each $n$ by $n^{-3}$. Its contribution to the sum of $D(n)G(n)/n$ can be summed one $p$ at a time. For this $p$ the contribution is
$$ \sum_{u=1}^A (p-u)^{-3}\frac{D(p-u)}{p-u}
\le \frac{4+o(1)}{\log p}\sum_{u=1}^A(p-u)^{-3}. $$
The contribution to the weighted sum of $W(n)$ is the left side of (1). Both error bounds are uniform in $N$ for all $p>N$. Consequently, given any $c>4$, all sufficiently large $N$ satisfy
$$
\sum_{n\ge N} n^{-3}\frac{D(n)G(n)}{n}
\le c\sum_{n\ge N} n^{-3} W(n).
$$
Reordering these nonnegative sums is valid. Both converge since $D(n),W(n)\le n$ and $G(n)\le4n$. If $S$ is infinite, the right-hand sum is positive on every tail: $p\in S$ sufficiently large gives the witness $d_1=1$ at $n=p-1$. Apply the tail inequality with $4<c<4+\epsilon$. If every positive-witness $n$ on that tail failed the claimed bound, its left-hand sum would be at least $(4+\epsilon)$ times the positive right-hand sum without the factor $c$. This contradiction proves the theorem.

The companion Lean files verify this argument for the project’s good-prime set, including the prime number theorem input, the uniform truncated estimate and the infinite-sum comparison. The written argument also covers arbitrary eligible endpoint sets. The finite census checks each prescribed shift through 15 million. [Lean theorem for the desk’s endpoints](CertifiedDispersion.lean) · [Audit](CertifiedDispersion.audit)
