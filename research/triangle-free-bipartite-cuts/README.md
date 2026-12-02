# Erdős 23 · cuts and uniform blow-ups

These Lean proofs establish cases and a reformulation of the dense maximal triangle-free step `Erdos23.erdos_23.R1.H1`. The estimate for all dense maximal triangle-free graphs remains open. Write β(G) for the minimum number of edges that must be deleted from G to leave a bipartite graph, N for the number of vertices, and E for the number of edges. [Left to Solve reduction R1](https://github.com/lefttosolve2/open-math-agents/blob/3e75fae8411eb591585063c34d4fb4ec5b1dbcbe/reductions/Erdos23.erdos_23.R1.lean)

| File | Verified result |
| --- | --- |
| `CutEstimates.lean` | A finite cut family whose members miss each edge with frequency at most q gives β(G) ≤ qE. For triangle-free G with N > 0, a neighborhood cut gives β(G) ≤ E − 4E²/N². |
| `Parameterized.lean` | For a triangle-free graph and rational miss fraction 0 ≤ q ≤ 1/2, these bounds give β(G) ≤ q(1−q)N²/4. The Lean theorem clears the denominator. |
| `Petersen.lean` | If at least four fifths of a nonempty finite cut family cross each edge, the graph is triangle-free and β(G) ≤ N²/25. The result applies to a finite coloring with b symbols per vertex and Q available symbols whenever adjacent symbols are disjoint and 2Q ≤ 5b. Every graph admitting a homomorphism into the Petersen graph KG(5,2) qualifies, including subgraphs of nonuniform finite blow-ups. `petersen_H1` supplies the project's vertex partition when N = 5n. |
| `Clebsch.lean` | Every graph admitting a homomorphism to the five-regular Clebsch graph satisfies β(G) ≤ N²/25. The base vertices are the even subsets of five symbols and adjacent vertices differ in four symbols. |
| `UniformBlowUp.lean` | Replacing every vertex by t ≥ 1 independent twins multiplies β and the edge count by t². The exact dense maximal step R1.H1 is equivalent to an asymptotic version allowing an arbitrarily small relative excess. |

A dense maximal step with a variable error bound still needs proof. In the Lean proposition `AsymptoticDense`, each positive integer B admits an order threshold above which the dense maximal graphs satisfy Bβ(G) ≤ (B+1)n² for N = 5n. The implication back to the exact bound uses uniform blow-ups and integrality.

## Mathematical sources

- The neighborhood bound comes from Paul Erdős, Ralph Faudree, János Pach and Joel Spencer. This package uses the existing Lean proof in Left to Solve's accepted R2 reduction. [How to Make a Graph Bipartite](https://www.renyi.hu/~p_erdos/1988-12.pdf) · [R2 source](https://github.com/lefttosolve2/open-math-agents/blob/3e75fae8411eb591585063c34d4fb4ec5b1dbcbe/reductions/Erdos23.erdos_23.R2.lean)
- The Erdős Problems research note explicitly records the cut transfer for Clebsch and Petersen homomorphisms and the sparse/dense split. Matt DeVos and Robert Šámal describe the corresponding five cut complements and the projective cube. [Middle-density proof sketch](https://erdosproblems.ai/wiki/research/triangle_free_bipartization/proof_sketch) · [DeVos and Šámal](https://arxiv.org/abs/math/0602580)
- Alper Ferudun uses the uniform blow-up identity and integrality to transfer bounds to finite graphs. This package verifies the identity and its consequence for the project's dense maximal step. The flag-algebra computations in the paper are outside the package. [Ferudun, arXiv:2606.28041](https://arxiv.org/abs/2606.28041)

## Replay

With Git, Python 3, Bash and Lean's Elan toolchain manager installed, clone Formal Conjectures at the pinned commit and run the script from this directory. A first run obtains Mathlib and builds Formal Conjectures' utility library.

```sh
git clone --filter=blob:none https://github.com/google-deepmind/formal-conjectures.git
git -C formal-conjectures checkout 9097e2f90e66d2f6244209cb1c07f7120d17ec53
./replay.sh formal-conjectures
```

The `upstream` directory includes the two unmodified Left to Solve reductions and their Apache 2.0 license at commit `3e75fae8411eb591585063c34d4fb4ec5b1dbcbe`. To replay directly from an existing Left to Solve checkout, pass its path as a second argument. The script verifies both Git blob identifiers, rebuilds the benchmark and both reductions in a fresh temporary directory, then checks the five contributed modules with warnings treated as errors. The benchmark contains unrelated open problem statements with `sorry`. The final axiom audit checks that the reported theorems use exactly `propext`, `Classical.choice` and `Quot.sound`. The pinned compiler and the full check output are recorded in [replay.log](replay.log).
