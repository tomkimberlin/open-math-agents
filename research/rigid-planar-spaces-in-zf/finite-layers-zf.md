# A choice-free metric from finite sets of continuous coordinates

Work in ZF. Let $I$ be a set and let $i\mapsto (X_i,\tau_i)$ be a family of compact spaces. Suppose a **single function** assigns to $(i,n)\in I\times\omega$ a finite set $F_{i,n}$ of continuous functions $X_i\to[0,1]$. Assume these functions separate points in each component. The topological sum has a compatible metric. If the assignment of layers is definable from the topology and commutes with homeomorphisms, the same is true of the component metrics.

For $x,y\in X_i$ set

$$
a_{i,n}(x,y)=\max\bigl(\{0\}\cup\{|f(x)-f(y)|:f\in F_{i,n}\}\bigr),\qquad
d_i(x,y)=\sum_{n=0}^\infty 2^{-n-1}a_{i,n}(x,y).
$$

Every maximum is the unique largest member of a nonempty finite set of reals. It needs neither an ordering of the functions nor a distinguished maximizer. Each $a_{i,n}$ is a continuous pseudometric bounded by one. For each continuous coordinate the triangle inequality bounds its difference by the sum of the two appropriate maxima, and the maximum of finitely many continuous real functions is continuous.

Define the series as the supremum of its finite initial sums of nonnegative terms. The partial sums are bounded by one, and the tail after the first $N$ summands is at most $2^{-N}$. These are real operations in ZF, for example on Dedekind reals. The series is continuous on $X_i\times X_i$ by the displayed uniform tail bound and continuity of finite partial sums. Symmetry, the zero diagonal and the triangle inequality pass to the limit. A coordinate distinguishing $x$ from $y$ supplies a positive summand, so $d_i$ is a metric of diameter at most one.

The identity from $(X_i,\tau_i)$ to $(X_i,d_i)$ is continuous because every metric ball is open by the continuity just proved. It is a homeomorphism. Indeed its domain is compact, and compact subsets of a Hausdorff space are closed in ZF. For the latter fact, to separate a point $x$ outside a compact subset $K$, take *all* open neighborhoods of points of $K$ that admit an open neighborhood of $x$ disjoint from them. A finite subcollection covers $K$, and intersecting the finitely many corresponding neighborhoods of $x$ separates $x$ from $K$. Only finite choice for one finite collection is involved, which is a theorem of ZF.

Give $(i,x),(j,y)$ distance $d_i(x,y)$ if $i=j$, and distance two otherwise. A path passing from a component through a different component and back pays four, while each within-component distance is at most one. All other triangle cases follow immediately from the component inequalities and nonnegativity. Balls of radius less than two recover exactly the neighborhoods within each component, so the resulting topology is the sum topology, for arbitrary $I$ and also for empty components.

All objects are defined by formulas with unique output from the specified family; Replacement collects the component metrics. A coordinate-preserving homeomorphism preserves the set of differences in every layer and hence the metric. The bare assertion that each space admits some such sequence of finite families does not supply an assignment on $I\times\omega$. In particular no planar embedding, coordinate family, or intrinsic metric follows here from rigidity alone.

The role of compactness in this argument is to recover the topology from point separation. More generally, for arbitrary $X$, the formula always gives the topology initially induced by all the coordinates when they separate points. Each coordinate is continuous for the metric since $|f(x)-f(y)|\le 2^{n+1}d(x,y)$ for $f\in F_n$. In the initial topology the block maxima and the uniformly convergent series are continuous, giving the reverse inclusion. This also supplies a version for noncompact spaces when the initial topology is known to be the given one.

The companion Lean file verifies the explicit analytic construction in ordinary mathlib. Its printed axiom list includes Lean's classical choice through standard constructions of the reals and topology. The preceding argument supplies the set-theoretic ZF proof. It makes no appeal to that Lean axiom list as a certificate of derivability in ZF.
