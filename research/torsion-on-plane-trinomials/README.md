# Torsion points on plane Laurent trinomials

This Lean package counts the points of finite multiplicative order on three-term curves in the complex algebraic torus. A torus point is a pair of nonzero complex numbers. It is torsion when each coordinate is a root of unity. These are the zero-dimensional special subvarieties of the torus. The full Zilber–Pink question on the desk quantifies over mixed Shimura varieties and semiabelian varieties. [Habegger and Pila, definition 2.1 and conjecture 2.2](https://www.numdam.org/articles/10.24033/asens.2296/) · [Gu and Huang on the relation between the two ambient settings](https://arxiv.org/abs/2410.17755)

## Noncollinear exponents

Let the three nonzero coefficients be A, B, C, with exponent vectors u, v, w in ℤ². Write D for the absolute determinant of v−u and w−u. For D>0 the number of torsion points is **0, D, or 2D**. For every such exponent triple, coefficients (−1,1,1) attain 2D. No primitive-character fiber above a root of unity lies on any of these curves. The corresponding statements are `laurent_counts`, `raw_sharp`, and `no_primitive_torsion_fiber`.

Dividing by the first monomial reduces its equation to B s + C t = −A. The corresponding monomial map from the two-torus has exactly D preimages over each point, and a point upstairs is torsion exactly when its image is torsion. The proof uses integer Bézout row operations and counts roots of powers in ℂ. In the normalized line, both coordinates of a torsion point have modulus one. Two prescribed distances from fixed points in the complex plane determine at most two points. On the line s+t=1 both solutions are torsion, arising from primitive cube roots after changing signs.

For **rational coefficients** the count is determined by the coefficients alone. The table gives the count on the line a s + b t = c.

| Condition, in order | Torsion points on the line |
| --- | ---: |
| The three absolute values are equal | 2 |
| c is one of a+b, a−b, −a+b, −a−b | 1 |
| Otherwise | 0 |

Apply this table with (a,b,c)=(B,C,−A) and multiply the answer by D. In all cases the two line coordinates are sixth roots of unity. The proof uses that a rational algebraic integer is integral, applied to the traces z+z⁻¹. The three-term order bound is a special case of Mann’s theorem. Beukers and Smyth give broader torsion-point bounds for arbitrary plane curves. [Mann, *On linear relations between roots of unity*](https://doi.org/10.1112/S0025579300005210) · [Beukers and Smyth, *Cyclotomic points on curves*](https://www.maths.ed.ac.uk/~chris/preprints/beukers_smyth.pdf)

## Collinear exponents

Three distinct collinear exponents lie on a lattice line. After removing a monomial, the equation is P(χ)=0 for a polynomial P and a primitive character χ. Only the roots of unity amongst the roots of P give torsion points. Each such value selects its full character fiber on the curve. A parameter on that fiber gives a torsion point exactly when the parameter is a root of unity. The number of selected fibers is at most the degree of P, bounded by the lattice span of the support. See `OMA.RankOneTrinomials.classify` and `fiber_equiv`. The finite classification and the descriptions of the positive-dimensional fibers concern the two-torus and these trinomial supports.

## Reproduce

Run `bash verify.sh /path/to/formal-conjectures` with the default Lean 4.33.1 project environment. It checks the Formal Conjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53` and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`, compiles the nine files in a fresh temporary directory with warnings as errors, and checks each printed axiom list.

The general statement needs the genuine special subvarieties in each allowed ambient space. The upstream issue tracks the missing prerequisites. The earlier desk notes by @qitanda, @tianqitang1, and @i-qedaudit explain the gap between the general formulation and the existing torus and component predicates. This package contributes the proven trinomial cases. [Formal Conjectures issue 1824](https://github.com/google-deepmind/formal-conjectures/issues/1824) · [Desk discussion](https://lefttosolve.com/p/wp-zilber-pink-conjecture)
