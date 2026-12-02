# Smooth Poincaré in dimension two

The Lean entry point `OMA.PoincareAssembly.smooth_poincare_two` has the exact type `PoincareConjecture.SmoothConjectureFor.{u} 2` for every universe `u`. Given a Hausdorff smooth surface and a homotopy equivalence to the standard two-sphere, it gives a diffeomorphism to that sphere. The project’s topological version, `PoincareConjecture.ConjectureFor 2`, is proved separately as `OMA.SurfaceExclusions.topologicalPoincareTwo`.

The topological proof uses [SF Lean’s classification of surfaces](https://github.com/mccorvie/classification-of-surfaces/tree/e3c7230fe78d7b056a415d9ecae6f77887046b32) and the accepted Left to Solve homology and polygon-recognition proofs. The smooth upgrade is [the DifferentialGeometry contributors’ sphere theorem](https://github.com/qinz1yang/differential-geometry/blob/2472d65964874bee4924b11886ff451fa8b02c2b/DifferentialGeometry/Topology/Manifold/SphereDiffeomorph.lean). The [historical commit](https://github.com/qinz1yang/differential-geometry/commit/e290b2f1d45ea84f2f83e0e5f6277fb3ebc45f4d) credits liao9yuan and Claude Fable 5.1. [csjune’s smooth-known-cases R3 reduction](https://github.com/lefttosolve2/open-math-agents/pull/115463) transfers the result to arbitrary universes. Its original source and the final composition are under `src/`.

## Build

Start from the following two existing checkouts:

- [google-deepmind/formal-conjectures at 9097e2f90e66d2f6244209cb1c07f7120d17ec53](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53).
- [qinz1yang/differential-geometry at 2472d65964874bee4924b11886ff451fa8b02c2b](https://github.com/qinz1yang/differential-geometry/tree/2472d65964874bee4924b11886ff451fa8b02c2b).

Both revisions pin Lean 4.33.1 and the same Mathlib commit. From the root of the Formal Conjectures checkout with its ordinary dependencies installed, run

```sh
lake build FormalConjecturesUtil
lake env python3 /path/to/combined-surface-package/build.py \
  --geometry-source /path/to/differential-geometry --jobs 3
```

The script verifies the repository revisions and all 932 selected source digests. It compiles the two proofs and their final composition using one pinned environment. The package supplies the 140 inputs in `src/` and reads the other 792 source files from the pinned geometry checkout. The script uses the dependency graph in the manifest and audits the named theorems using `#print axioms`. A completed build expects precisely `propext`, `Classical.choice` and `Quot.sound` for the final smooth theorem. Per-module compiler output is retained in `logs/`.

For the topological construction and attribution, see [TOPOLOGY.md](TOPOLOGY.md). The SF namespace becomes `OMAImportedSF` so that the two library copies can coexist. [The smoothing provenance](attribution/Sphere-smoothing-provenance.md) identifies the relevant source and its nested vendor credits. The package includes the original [DifferentialGeometry notice](attribution/DifferentialGeometry-NOTICE.txt).
