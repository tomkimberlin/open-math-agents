# Positive z-measures and limit shapes

For fixed admissible z,z′, write Yₙ for the random Young diagram of size n.
Its unit-area profile uses isotropic division by √n. On this scale the area
inside every fixed bounded observation window tends to zero in probability.
Consequently no fixed measurable set of unit area is a limit in area of
symmetric difference. In fact that symmetric difference tends to 2 for each
fixed unit-area set. The familiar sup-norm boundary formulation does have a
degenerate limit, the empty V. In coordinates u=x−y and v=x+y the supremum of
the excess above |u| is twice the Durfee size divided by √n.

Borodin and Olshanski compare the Plancherel and z-measures on page 5 and
classify the admissible parameters in Proposition 1.8. Strict positivity on
every partition comprises the principal and complementary series. The other
nonnegative series has at most a fixed number of rows or, after transposition,
columns. For z=z′=1 a single row has probability one at each n.
[Random partitions and the Gamma kernel](https://arxiv.org/pdf/math-ph/0305043)

Along the coherent growth process, row and column lengths divided by n converge
coordinatewise to a random point (α,β) of the Thoma simplex. This follows by
disintegration into the extreme Gibbs measures and the strong law in Corollary
7.19 of Borodin–Olshanski. The z-spectral law satisfies ∑ᵢ(αᵢ+βᵢ)=1 almost
surely, by Olshanski's Theorem 6.1. For almost every path and every ε>0, choose a finite K, depending on that
path and ε, whose first K limiting rows and columns have total mass greater
than 1−ε. The counted area of the first K rows and the first K columns differs
from the sum of their lengths by at most K² cells.
[Young-graph strong law](https://storage.lpetrov.cc/courses/ART2022/Borodin-Olshanski-book.pdf)
[No-dust theorem](https://arxiv.org/pdf/math/9804086#page=25)
[Explicit summary, Theorem I](https://arxiv.org/pdf/math/9810015#page=4)

The K rows or columns cover at most 2KL cells of an L by L square. Thus whenever
L=o(n) the normalized area in that square tends to zero almost surely under
the coherent coupling, hence in probability for the individual z-measures.
For the half-open rescaled diagrams a window [0,R]² intersects cells only
inside the square of side ⌈R√n⌉+1. Taking R=2 bounds the normalized square of
the Durfee size as well. For any fixed unit-area D use exhaustion by bounded
windows to obtain area(Yₙ∩D)→0, and use area(Yₙ△D)=2−2 area(Yₙ∩D).

On the different, linear scale, nondegenerate parameters have a random Thoma
limit of full topological support. In particular the distribution of λ₁/n
cannot concentrate at a single number. The degenerate one-row example has a
deterministic linear-scale shape.
[Olshanski's full-support theorem](https://arxiv.org/pdf/1809.07125#page=2)

The site template was unformalized; the one prior MathOverflow answer identifies
the differing edge and bulk scales but does not prove the asserted absence of
a deterministic area shape. The Lean statement takes size fixed. For a
negative-binomial mixture with ξ↑1 the diagram size tends to infinity in
probability, so conditioning on the size gives the same conclusion if each
diagram is normalized by its own √|λ|.
[Original question and answer](https://mathoverflow.net/questions/206938/no-limit-shape-for-random-young-diagrams-under-z-measure)

For the degenerate parameters the fixed bound on the number of rows or columns
directly gives at most mL cells in the observation window, where m is that bound.
For nondegenerate parameters the probabilistic input is Olshanski’s theorem.

The accompanying Lean file checks the deterministic strip and square counts,
the escape of cell mass under the full-coordinate hypothesis, the Durfee-size
limit, and convergence of symmetric difference from local escape and tightness.
The spectral law and the strong law are used from the cited publications.
