# Four-cycle attachments at the extremal threshold

Erdős Problem 60 asks how many quadrilaterals a graph must contain once it has one edge more than the maximum for a quadrilateral-free graph. The weak eventual question asks for at least two when the graph is sufficiently large. This package proves structural restrictions in Lean and checks bounded edits of four particular finite examples. The eventual question remains open. [Problem and references](https://www.erdosproblems.com/60)

## One vertex in an extremal graph

Let F be an extremal quadrilateral-free graph. Delete a vertex v to form H and remove one vertex a from its old neighborhood, leaving a set U. Let R consist of the vertices outside U which share no neighbor in H with any member of U.

Any two distinct p and q in R share exactly one neighbor c in H. If they had no common neighbor, reattaching v to U together with p and q would gain an edge while preserving square-freeness. Two common neighbors already make a square in H. Each vertex of R outside the neighborhood of c now gives a distinct ordered pair of neighbors of p and q, both different from c. Consequently

    |R ∖ N_H(c)| ≤ (degree_H(p) − 1)(degree_H(q) − 1).

If a graph has one square and one edge above the extremal number, deleting a square edge gives the extremal graph F to which this argument applies. The attachment maximum builds on @tunwinlat’s desk note 997949. The theorem for an arbitrary vertex in a finite host is `residual_bound_at_vertex` in `ExtremalAttachments.lean`. [Left to Solve discussion](https://lefttosolve.com/p/Erdos60.erdos_60.variants.two_copies)

## Two nonadjacent vertices

Add two nonadjacent vertices to a square-free graph G, with respective old neighborhoods A and B. Call a neighborhood thin when it contains at most one neighbor of each old vertex. The resulting graph is square-free exactly when both neighborhoods are thin and their intersection has size at most one.

If both are thin and their intersection has size two, `one_square` proves that the resulting graph has exactly one subgraph isomorphic to Mathlib’s `cycleGraph 4`. An edge between the two common sites is allowed. The subgraph count counts every cycle once regardless of orientation or starting point.

If this construction has one edge more than the extremal number, `exact_exchange_bound` proves that the greatest attainable sum of sizes of two square-free replacement neighborhoods is precisely |A| + |B| − 1. Removing one common site from either of the two neighborhoods attains it. The proof reuses the subgraph-labeling argument from the author's earlier order-38 certificate. [Order-38 proof](https://github.com/tomkimberlin/open-math-agents/tree/research/erdos-60-finite-orders/research/erdos-60-finite-orders)

## Finite searches

An exhaustive four-vertex edit search at 39 vertices and 123 edges and at 40 vertices and 128 edges covers four seeds. It tests every choice of four vertices, giving 347,282 blocks in all. For each seed, every one-square graph with its order and edge count must differ from it on edges requiring at least five vertices to cover. The search leaves open the existence of examples elsewhere at both orders. The included independent checker counts cycles and checks positive and negative controls. Seed construction and provenance are recorded in the [search documentation](search/README.md).

## Reproduce

Run `bash verify.sh /path/to/formal-conjectures` against Lean 4.33.1, Formal Conjectures at `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. The four Lean files build from source with warnings as errors. The audit checks every reported declaration for precisely `propext`, `Classical.choice`, and `Quot.sound`. The finite search uses only C++17 and Python 3 and has its own reproduction commands.
