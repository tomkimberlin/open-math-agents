# Smooth uniqueness of the two-sphere

`Homeomorph.nonempty_diffeomorph_sphere` upgrades a homeomorphism from a Hausdorff smooth surface to the standard unit sphere in Euclidean three-space. It gives a diffeomorphism from the sphere to the surface. The stronger pointed theorem lets the diffeomorphism agree with the original homeomorphism at one specified point. The hypotheses contain neither compactness nor second countability. [Pinned Lean source](https://github.com/qinz1yang/differential-geometry/blob/2472d65964874bee4924b11886ff451fa8b02c2b/DifferentialGeometry/Topology/Manifold/SphereDiffeomorph.lean#L50)

The historical DifferentialGeometry commit is `2472d65964874bee4924b11886ff451fa8b02c2b`. It and the Left to Solve checkout both use Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. The upstream Lean file has SHA-256 `b27d426f586a8b5f6cd68b055f1ef0934e913b0af9130369895fc49629307660`. Git attributes the commit that introduced this file to liao9yuan and records Claude Fable 5.1 as co-author. [Historical commit](https://github.com/qinz1yang/differential-geometry/commit/e290b2f1d45ea84f2f83e0e5f6277fb3ebc45f4d)

The project uses Apache 2.0. The transitive imports also use four vendored libraries, covered by the project's NOTICE and nested license and modification records.

- Álvaro Begué's Schoenflies development. [Vendor files](https://github.com/qinz1yang/differential-geometry/tree/2472d65964874bee4924b11886ff451fa8b02c2b/DifferentialGeometry/External/Schoenflies)
- Joseph Tooby-Smith and the Tau Ceti contributors' analytic and manifold results. [Vendor files](https://github.com/qinz1yang/differential-geometry/tree/2472d65964874bee4924b11886ff451fa8b02c2b/DifferentialGeometry/External/TauCeti)
- Ayush Khaitan and contributors' CanonicalTopology. The vendor's notice credits adapted pieces of plby/HopfProblem. [Vendor files](https://github.com/qinz1yang/differential-geometry/tree/2472d65964874bee4924b11886ff451fa8b02c2b/DifferentialGeometry/External/CanonicalTopology)
- The ClassificationOfSurfaces contributors, including Ryan McCorvie, Steven Sivek and Kai Lam. The smoothing closure imports selected planar topology and triangulation modules. [Vendor files](https://github.com/qinz1yang/differential-geometry/tree/2472d65964874bee4924b11886ff451fa8b02c2b/DifferentialGeometry/External/ClassificationOfSurfaces)

## Local replay

From this scratch directory run `python3 -u build_closure.py > replay.log 2>&1`. The script reads the import graph of `SphereDiffeomorph`, uses the Formal Conjectures toolchain and cached Mathlib, and writes each project's object under `oleans/`. At the pinned commit it selects 792 external modules totaling 12,108,626 source bytes. An initially empty `oleans/` gives a full local replay. Existing compiled modules allow a stopped run to resume.

The endpoint adapter in `SurfaceUpgrade.lean` inverts the resulting diffeomorphism. Its second theorem composes this upgrade with a supplied proof of the topological `ConjectureFor 2`, at the universe quantified by that topological statement. The attached source build is independent of the surface classification proof. From this directory, `sh check-adapter.sh > audit.log 2>&1` checks the endpoint and prints its axioms, using the project's original Poincaré declarations compiled under the same pin in the sibling dimension-one scratch directory.
