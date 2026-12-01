# Counting hardness of degree-zero K-theory from a facet list

Suppose a finite simplicial complex is specified by its vertices and maximal faces. Computing the free rank of unreduced complex $KU^0$, real $KO^0$, or complex $KU^0$ completed at any fixed prime is #P-hard under polynomial-time, nonadaptive oracle reductions. Two queries suffice in either complex theory and four in the real theory. Consequently an oracle returning rank and invariant factors also decides SAT under polynomial-time Cook reductions, with the output convention below. This answers the lower-bound part of Jeremy Hahn's question for the facet encoding. [Original question](https://mathoverflow.net/questions/125745/computational-complexity-of-topological-k-theory)

## Facets and Euler characteristic

Roune and Sáenz-de-Cabezón reduce #SAT to the reduced Euler characteristic of a complex given by its facets. Their counting problem EulerChar has nonnegative output $\widetilde\chi(X)+2^{N-1}$ for $N>0$ vertices. The known shift has $O(N)$ bits. Their signed reduction already gives hardness for $\widetilde\chi$ itself. [Theorem 1 and §2.2](https://arxiv.org/pdf/1112.4523#page=3)

More explicitly, for a CNF with $n\ge1$ variables and $k$ clauses, form one triangle on labels $T_i,F_i,D_i$ for each variable and add one vertex per clause. Join a clause vertex to $T_i$ for an occurrence of the positive literal and to $F_i$ for a negative occurrence. On the resulting $N=3n+k$ vertices take the complement of each edge as one facet of $X$. For $I$ the independent sets, the paper's two parity identities give

$$
\#\mathrm{SAT}=(-1)^n \sum_{S\in I}(-1)^{|S|}
              =(-1)^{n+N}\widetilde\chi(X)=(-1)^k\widetilde\chi(X).
$$

Thus for an odd number of clauses one negates the raw reduced Euler characteristic to recover the count. All facets have $N-2$ vertices. Their number is at most $3n$ plus the number of literal occurrences. The zero-variable case can be evaluated directly. [Proof of Theorem 1](https://arxiv.org/pdf/1112.4523#page=4)

These examples can have any prescribed fixed connectivity. A subset fails to be a face exactly when it is a vertex cover. It takes at least two vertices to cover each of the $n$ disjoint triangles. Every subset of at most $2n-1$ vertices is therefore a face. The full $(2n-2)$-skeleton of a simplex is $(2n-3)$-connected by cellular approximation, and adjoining higher-dimensional cells preserves that connectivity. Adding fresh variables forced by unit clauses preserves the number of assignments and makes $n$ as large as the fixed connectivity requires. The parity correction uses the resulting clause count.

## Recovering the Euler characteristic from ranks

Write $Y_j=\Sigma^j X$ for the iterated unreduced suspension and take $X$ with at least one vertex. Joining with a pair of isolated vertices realizes one suspension. Each old facet $F$ contributes exactly the two new facets $F\cup\{u\}$ and $F\cup\{v\}$. Hence $Y_j$ has $N+2j$ vertices, $2^j$ times as many facets, and each facet is $j$ vertices larger. All four potential queries have polynomial bit length and can be prepared before any answer arrives. The construction also preserves purity.

Let $\widetilde b_i=\dim_\mathbb Q\widetilde H^i(X;\mathbb Q)$. Suspension shifts reduced cohomology up by one, including the contribution of extra connected components in degree zero. The rational Chern character identifies $KU^0(Y)\otimes\mathbb Q$ with the sum of the even-degree rational cohomology groups. For $q_j=\operatorname{rank}_{\mathbb Z}KU^0(Y_j)$ this gives

$$
q_j=1+\sum_{i+j\equiv0\pmod 2}\widetilde b_i,\qquad
\widetilde\chi(X)=q_0-q_1,\qquad \chi(X)=1+q_0-q_1.
$$

If $KU^0(Y)=\mathbb Z^q\oplus T$ with $T$ finite, its $p$-adic completion is $\mathbb Z_p^q\oplus T[p^\infty]$. Its $\mathbb Z_p$-rank is the same $q$, for every fixed prime including 2. [Atiyah–Hirzebruch, §2.4](https://ncatlab.org/nlab/files/AtiyahHirzebruch61.pdf)

For real K-theory, complexification identifies $KO^0(Y)\otimes\mathbb Q$ with the conjugation-invariant part of rational $KU^0(Y)$. Realification followed by complexification sends $z$ to $z+\overline z$, and their reverse composite doubles real classes. Conjugation multiplies the Chern character component in degree $2i$ by $(-1)^i$, as follows from the splitting principle and conjugation of line bundles. Thus for $r_j=\operatorname{rank}_{\mathbb Z} KO^0(Y_j)$,

$$
r_j=1+\sum_{i+j\equiv0\pmod4}\widetilde b_i,\qquad
\widetilde\chi(X)=r_0-r_1+r_2-r_3,\qquad
\chi(X)=1+r_0-r_1+r_2-r_3.
$$

In particular $r_1-1$ counts degrees $3\bmod4$, and $r_3-1$ counts degrees $1\bmod4$.

## Encoding and verification

Use an oracle for rank alone, or an invariant-factor oracle whose first output field is the binary free rank with a self-delimiting boundary. A query on $V$ vertices has at most $2^V$ simplices, so the rank has at most $V+1$ binary digits. For example, the Lean statement escapes each digit by prefixing a one and ends the field with a zero. The reduction reads this prefix one bit at a time, keeps the rank, and overwrites the answer tape at the next query. Its running time is independent of the length of the torsion suffix. This is the oracle model in which the response is installed in one oracle step and subsequent access costs a step per symbol. A polynomial-time algorithm outputting all invariant factors would in particular give polynomial-time access to that prefix.

The formalization of the original question measures input by the length of a list containing **every nonempty simplex**. In that convention the alternating face count computes $\chi$ in polynomial time. Expanding just one facet of $N-2$ vertices from the reduction can take $2^{N-2}-1$ nonempty faces. The lower bound here applies to compressed facet input. Hardness of the all-face problem remains a separate question.

The companion Python 3 script normalizes facets, builds the suspensions, enumerates their faces for these small tests and computes rational boundary ranks by exact integral elimination. It checks the formulas for 11 complexes, including disconnected examples, a wedge of two circles, spheres through dimension four and two CNF gadgets. A separate exhaustive check of 73 short two-variable formulas compares the signed facet Euler characteristic with direct assignment counts. These computations test the finite constructions and arithmetic. The general reduction follows from the preceding proof.

    python3 facet_hardness.py
