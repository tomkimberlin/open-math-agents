# Smooth Poincaré recognition in dimension six

The checked adapter proves `PoincareConjecture.SmoothConjectureFor.{u} 6` from the exact signature of Boris Alexeev’s theorem for closed smooth six-manifolds. The project allows an arbitrary-universe Hausdorff manifold and supplies a homotopy equivalence with the standard sphere. The adapter derives compactness, passes to a second-countable manifold in universe zero, transports the original smooth atlas, and takes the resulting diffeomorphism back to the original manifold. Its axiom audit lists only `propext`, `Classical.choice`, and `Quot.sound`. [Project target](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/Millennium/Poincare.lean#L81-L83)

Alexeev’s implementation first derives a homeomorphism from a homotopy equivalence of a closed six-manifold with the metric unit sphere in real Euclidean seven-space. It then obtains a diffeomorphism for the original atlas using smooth six-sphere rigidity. The input hypotheses in `ClosedClassification` reproduce that implementation, including both universe-zero restrictions and the finrank hypothesis. [Smooth implementation](https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/Wikipedia/SmoothSixDPoincare/Diffeomorphism.lean#L13-L20) · [Smale recognition step](https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/Wikipedia/SmoothSixDPoincare/TheoremA.lean) · [Sphere definition](https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/Wikipedia/SmoothSixDPoincare/Statement.lean)

**Verification status.** The adapter was checked on the project’s Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. Alexeev’s implementation is pinned to Lean 4.33.0 and Mathlib `db584cd6d46c92f209a44c0f1c829460d327499d`. We verified the source selection and scanned the transitive local imports. We have yet to compile that closure on the project pin. The unconditional wrapper in `src/UpstreamSix.lean` is available for the resulting port. The upstream Comparator specifies the three standard axioms and enables Nanoda. A completed upstream Comparator run at the exact commit could not be independently verified. [Upstream configuration](https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ComparatorChallenges/Wikipedia/SmoothSixDPoincare.json)

## Replaying the adapter

With the pinned Formal Conjectures checkout and its ordinary Mathlib and `FormalConjecturesUtil` caches available, run the following from this folder.

```sh
python3 verify.py /path/to/formal-conjectures
```

The script creates a fresh temporary folder, checks the compiler and source hashes in `pins.json`, recompiles the bundled Formal Conjectures statement and both accepted Left to Solve prerequisites, and checks the adapter’s axiom list. The original problem statement contains admissions for unrelated conjectures. The axiom check covers the declarations the adapter actually uses. The recorded run is in `adapter-audit.txt`.

If the full upstream implementation has been ported and compiled on the project pin, `python3 verify.py /path/to/formal-conjectures --upstream-oleans /path/to/ported/library` also checks the upstream theorem, the exact type match, and the final unconditional theorem. A release rebuild with this option must additionally record the ported source hashes and edits.

## Source selection

`scan.py` verifies the seven designated source files against the exact Alexeev commit. It recursively follows the implementation’s imports and checks every local file against its Git blob. The local closure contains 8,547 modules and 39,002,658 source bytes across four subtrees. It imports 663 distinct external library modules. The lexical scan found no explicit admissions, custom axioms, native-decision calls, or source-level bypasses among its listed tokens. The separate Comparator challenge statement with placeholders is outside the implementation closure. The source inspection can be repeated without a Lean build.

```sh
git clone --filter=blob:none --no-checkout https://github.com/plby/lean-proofs.git alexeev
git -C alexeev sparse-checkout init --cone
git -C alexeev sparse-checkout set src/latest/Wikipedia/HopfProblem src/latest/Wikipedia/HomotopyGroupsOfSpheres src/latest/Wikipedia/NoExoticSixSphere src/latest/Wikipedia/SmoothSixDPoincare
git -C alexeev checkout --detach 8822f7ddef30fadbd92e1c6ab4ed897af356af5e
python3 scan.py alexeev
```

The digest of the sorted source path and Git blob manifest is `628a41eaffed2e7697d195431157a41f9ebb89c1e4cc7391e6b746689fced94f`. Pass `--manifest manifest.txt` to reproduce the manifest itself. The scan summary is in `source-scan.json`.

A later extraction of smooth six-sphere rigidity starts with a homeomorphism. The original full development supplies the homotopy-to-homeomorphism step that the project additionally requires. For the other high dimensions in the active claim (5, 12, 56, 61), the bounded search found no matching implementation. A relevant published Lean h-cobordism theorem assumes specific compact regular-level strip data, simple connectivity of the strip and its boundary levels, and a homotopy-equivalence inclusion. Those geometric hypotheses still require proof for a given homotopy sphere. [Extracted six-sphere rigidity](https://github.com/deancureton/lean-proofs/blob/613af5fc94f43562c18d4e9ae8936beebaaf1b29/Wikipedia/NoExoticSixSphere/Classification.lean) · [h-cobordism strip theorem](https://github.com/deancureton/differential-geometry/blob/67e3631e3b8f532a31ac2375b2d50a4369044eec/DifferentialGeometry/Topology/Cobordism/HCobordism.lean#L68-L76)

## Attribution

The proof of `SixBridge` specializes the finite-chart compactness and smooth small-model transport in @suyuuki439425-del’s accepted known-cases R1 reduction. The compactness premise is @timlantin’s accepted proof of H1, which credits @ivillar, @ppleskov, @Jakeybakeypants, @marcusbuffett, and the PoincareLib contributors. These two source files are bundled unchanged under module filenames that reproduce the project’s staged imports. Their original attribution and license notices are retained. The attached Apache License is from the Left to Solve repository. [R1 reduction](https://github.com/lefttosolve2/open-math-agents/blob/3e75fae8411eb591585063c34d4fb4ec5b1dbcbe/reductions/PoincareConjecture.poincare_conjecture.variants.smooth_known_cases.R1.lean#L262-L281) · [H1 implementation](https://github.com/lefttosolve2/open-math-agents/blob/3e75fae8411eb591585063c34d4fb4ec5b1dbcbe/proofs/PoincareConjecture.poincare_conjecture.variants.smooth_known_cases.R1.H1.lean)
