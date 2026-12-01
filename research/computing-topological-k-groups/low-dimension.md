# Integral complex K-theory in dimensions at most five

For a finite complex X of dimension at most five, KU⁰(X) has one rank summand per connected component. The remaining group has elements (a,b) in H²(X;ℤ) × H⁴(X;ℤ). Its operation is

$$
(a,b)+(x,y)=(a+x,b+y+a\smile x).
$$

Indeed, the map BU → K(ℤ,2) × K(ℤ,4) representing c₁ and c₂ induces isomorphisms on homotopy groups through degree five. Bott periodicity gives the homotopy groups of BU. On a Bott generator on the 2j-sphere the top Chern class has absolute value (j−1)! for j=1,2. The target has zero π₆, so the homotopy fiber is 5-connected. Cellular lifting for a map and for a homotopy on X×I gives the asserted classification as a set. The Whitney product formula gives the displayed addition for virtual bundles as well. This uses the stable classifying space and therefore applies in dimension five even when rank-two bundles are unstable. [Hatcher, *Vector Bundles and K-Theory*, §§2.2 and 4.1](https://pi.math.cornell.edu/~hatcher/VBKT/VB.pdf)

A polynomial-time construction in the explicit all-faces encoding follows. Find integral cocycle representatives for Smith generators of H² and a Smith presentation of H⁴ using integer boundary matrices with their unimodular transformations. For each H² generator x of finite order m, lift x to (x,0). Its relation in the extension is

$$
m(x,0)=\left(0,\binom{m}{2}x\smile x\right).
$$

Free H² generators have no relations. Append the H⁴ presentation, express the self-cups in those coordinates by the simplicial Alexander–Whitney formula, and take the Smith form of the combined relation matrix. These relations are complete because a relation projects to a relation in H², and subtracting its chosen lifted relations leaves exactly an H⁴ relation. Matrix dimensions are bounded by the input length. The fixed-degree cup cochains require a product of two entries for each 4-simplex. Polynomial-bit-time Smith factorization with transformations, matrix multiplication and binary arithmetic thus suffice. [Kannan–Bachem, *Polynomial Algorithms for Computing the Smith and Hermite Normal Forms of an Integer Matrix*](https://doi.org/10.1137/0208040)

The accompanying Lean proof verifies the twisted group law, the full block presentation and the binomial correction for integral generators, and exhibits the nonsplit extension of ℤ/2 by ℤ/2 as ℤ/4. The geometric classification and the runtime estimate above use the cited mathematics.
